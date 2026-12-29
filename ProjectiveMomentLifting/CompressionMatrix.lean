import ProjectiveMomentLifting.CompressionMoments

noncomputable section
namespace ProjectiveMomentLifting.Sampling
open MeasureTheory Haar OrbitLaw Grouped Transfer Positive Rates Quotient Finite
open scoped InnerProductSpace Classical
variable {K : Type} [RCLike K] {d : ℕ}
local notation "V" => Space K d

theorem unit_vec {x : V} (hx : ‖x‖ = 1) : UnitVec (x : Vec K d) := by
  have h : ‖x‖^2 = ∑ i, ‖x i‖^2 := by rw [PiLp.norm_sq_eq_of_L2]
  rw [hx,one_pow] at h
  exact h.symm

theorem extend_ray {f : Vec K d → ℝ} (hf : BorelRay f) {r : ℝ} (hr : r ∈ Radii f) :
    ∃ (F : V → ℝ) (C c : ℝ), @Measurable _ _ (borel V) _ F ∧ Phase F K ∧
      (∀ x, |F x| ≤ C) ∧ (∀ x, ‖x‖ = 1 → F x = f x) ∧
      Frames K (Fin (Module.finrank K V)) F c r := by
  letI := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI := borel (Vec K d)
  letI : BorelSpace (Vec K d) := ⟨rfl⟩
  obtain ⟨hm,⟨C,hC⟩,he⟩ := hf
  obtain ⟨c,hc⟩ := hr
  let F := fun x : V => if ‖x‖ = 1 then f x else 0
  have e (x) (hx : ‖x‖ = 1) : F x = f x := if_pos hx
  refine ⟨F,|C|,c,?_,?_,?_,e,?_⟩
  · have h : Continuous (fun x : V => (x : Vec K d)) :=
      continuous_pi fun i => (EuclideanSpace.proj i).continuous
    exact Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
      (hm.comp h.measurable) measurable_const
  · intro z hz x
    by_cases hx : ‖x‖ = 1
    · rw [e _ (by rw [norm_smul,hz,hx,one_mul]),e _ hx]
      exact he _ (unit_vec hx) z hz
    simp [F,norm_smul,hz,hx]
  · intro x
    unfold F
    split
    next hx => exact (hC _ (unit_vec hx)).trans (le_abs_self _)
    next => simp
  · rw [show Module.finrank K V = d from finrank_euclideanSpace_fin]
    intro b ho
    simp_rw [fun i => e _ (ho.1 i)]
    exact hc _ (basis_of_orthonormal ho)

set_option maxHeartbeats 700000 in
theorem price_matrix (p : Plan) (hd : p.d = d)
    {u : V} (hu : ‖u‖ = 1)
    {F : V → ℝ} (hf : @Measurable _ _ (borel V) _ F)
    {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    letI := borel V
    letI : BorelSpace V := ⟨rfl⟩
    ∃ A : Square K d, Hermitian A ∧ ∀ x : V, ‖x‖ = 1 →
      Q A x = ∫ y, price p.d p.a 1 (height K x y)*F y ∂sphere K u := by
  letI := borel V
  letI : BorelSpace V := ⟨rfl⟩
  have hf' : Measurable F := hf
  have hdim : Module.finrank K V = p.d := finrank_euclideanSpace_fin.trans hd.symm
  obtain ⟨T,hT,hq⟩ := Representation.exists_representation (𝕜 := K) p.n hf
    ⟨C,fun y _ => hb y⟩ (support (𝕜 := K) hu)
  let b := EuclideanSpace.basisFun (Fin d) K
  obtain ⟨A,hA,hA'⟩ := matrix_representation b T hT
  refine ⟨A,hA,?_⟩
  intro x hx
  have ex : realize b x = x := by
    simpa [realize,b,EuclideanSpace.basisFun_repr] using b.sum_repr x
  rw [hA',ex,hq _ hx,hdim]
  have hi : Integrable F (sphere K u) := bounded_integral hf' hb
  have ht : Integrable (fun y => height K x y * F y) (sphere K u) := by
    refine (integrable_const C).mono' ((height_cont x).measurable.mul hf').aestronglyMeasurable ?_
    filter_upwards [support hu] with y hy
    have hj := height_mem (𝕜 := K) hx hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hj.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hj.2).trans (hb _)
  simp only [one_mul]
  change p.d*((p.d*p.a+1)*(∫ y, height K x y * F y ∂sphere K u) -
    p.a*(∫ y, F y ∂sphere K u)) = _
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (ht.const_mul _) (hi.const_mul _),← integral_const_mul]
  congr 1
  funext y
  unfold price
  ring

theorem shift (p : Plan) (hd : 16 ≤ p.d) {r z : ℝ} (_hr : 0 < r) (hz : |z| ≤ r) :
    let s := (16/(p.d:ℝ))*z
    |s| ≤ 16/(p.d:ℝ)*r ∧
    ∀ w : ℝ, |w - (p.L-1)*z| ≤ (1+p.L)*r → |w-s| ≤ 4*r := by
  have hd' : (16:ℝ) ≤ p.d := by exact_mod_cast hd
  have he : 16/(p.d:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hd'
  obtain ⟨hl,hu⟩ := excess p (by omega)
  have hv : |p.L-1-16/(p.d:ℝ)| ≤ 3-p.L := by
    rw [abs_le]
    constructor <;> linarith [show 16/(p.d:ℝ) = 2*(8/(p.d:ℝ)) by ring]
  constructor
  · dsimp
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16/(p.d:ℝ))]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  · intro w hw
    rw [show w-16/(p.d:ℝ)*z = (w-(p.L-1)*z) + (p.L-1-16/(p.d:ℝ))*z by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [hw,mul_le_mul hv hz (abs_nonneg _) ((abs_nonneg _).trans hv)]

end ProjectiveMomentLifting.Sampling
