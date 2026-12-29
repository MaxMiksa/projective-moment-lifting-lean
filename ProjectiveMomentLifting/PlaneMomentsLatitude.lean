import ProjectiveMomentLifting.HigherLiftFields

/-! The latitude operator on centered powers is a binomial average of
normalized mixed powers for both the real and the complex field. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory HighOrder HigherLift HigherBeta Haar OrbitLaw Finset

def weight (i : ℕ) (s : ℝ) (k : ℕ) := (i.choose k : ℝ) * s^k * (1-s)^(i-k)

theorem weight_sum (i : ℕ) (s : ℝ) : ∑ k ∈ range (i+1), weight i s k = 1 := by
  calc
    _ = (s+(1-s))^i := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      unfold weight
      ring
    _ = 1 := by simp

def kernel (p : Plan) (t : ℝ) (k l : ℕ) := monomial k l t / mass p k l - 1

def latitudeSum (i : ℕ) (s : ℝ) (F : ℕ → ℕ → ℝ) :=
  ∑ k ∈ range (i+1), weight i s k * F k (i-k)

theorem centered_sum (p : Plan) (s t : ℝ) (i : ℕ) :
    (∑ k ∈ range (i+1), multiplicity p i k * (t*s)^k *
      ((1-t)^(i-k) * ((1-s)^(i-k) * (mass p (i-k) 0 / mass p 0 (i-k))))) / mass p i 0 - 1 =
      latitudeSum i s (kernel p t) := by
  unfold latitudeSum kernel
  simp only [mul_sub _ _ (1:ℝ),mul_one,sum_sub_distrib,weight_sum]
  rw [sum_div]
  congr 1
  apply sum_congr rfl
  intro k hk
  have he : k+(i-k) = i := by have := mem_range.mp hk;omega
  have e := normalization p k (i-k) i he
  have h := (div_eq_iff (mass_pos p k (i-k)).ne').mpr e.symm
  rw [mul_pow,weight,monomial]
  calc
    _ = (multiplicity p i k * (mass p (i-k) 0 / mass p 0 (i-k))) *
        (t^k*(1-t)^(i-k)) * (s^k * (1-s)^(i-k)) / mass p i 0 := by ring
    _ = _ := by
      rw [← h]
      have := mass_pos p i 0
      have := mass_pos p k (i-k)
      field_simp
      ring

universe u v
variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

include b in
theorem latitude_power (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hc : Circular.{u,v} 𝕜 p) {x z r : E} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1)
    {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ p.j) :
    average 𝕜 x (fun y => height 𝕜 z y ^ i) r / mass p i 0 - 1 =
      latitudeSum i (height 𝕜 x z) (kernel p (height 𝕜 x r)) := by
  have hd : 2 ≤ Module.finrank 𝕜 E := by
    rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin]
    have := dim p
    omega
  obtain ⟨w,hw,ho⟩ := perpendicular (𝕜 := 𝕜) hd hx
  let t := height 𝕜 x r
  let s := height 𝕜 x z
  have ht : t ∈ Set.Icc (0:ℝ) 1 := height_mem hx hr
  let A := (Real.sqrt t:𝕜)*ip z x
  let Z := fun v : fixer 𝕜 x => (Real.sqrt (1-t):𝕜) * ip z (v.val.val w)
  have hm : Continuous Z :=
    continuous_const.mul (continuous_const.inner ((eval_cont w).comp continuous_subtype_val))
  have hA : ‖A‖^2 = t*s := by
    unfold A
    rw [norm_mul,mul_pow,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ht.1,norm_inner_symm]
    rfl
  have e := hc (fixer 𝕜 x) (uniform _) A Z hm (transverse ho z _) i hi hj
  have eZ (l : ℕ) : (∫ v, (‖Z v‖^2)^l ∂uniform (fixer 𝕜 x)) =
      (1-t)^l * ((1-s)^l * (mass p l 0 / mass p 0 l)) := by
    simp only [Z,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr ht.2),integral_const_mul]
    change (1-t)^l * average 𝕜 x (fun y => height 𝕜 z y ^ l) w = _
    rw [reciprocal,orthogonal_row hx hw ho hz,← orthogonal_mass p b hn hx hw ho l,
      mul_div_cancel_left₀ _ (mass_pos p 0 l).ne']
  simp_rw [hA,eZ] at e
  rw [← profile_eq hx hw ho (power_phase z i) hr,profile,Haar.average]
  have ev (v : fixer 𝕜 x) : height 𝕜 z (v.val.val (meridian 𝕜 x w t)) = ‖A + Z v‖^2 := by
    rw [height,meridian,map_add,map_smul,map_smul,show v.val.val x = x from v.property,
      inner_add_right,inner_smul_right,inner_smul_right]
  change (∫ v : fixer 𝕜 x, height 𝕜 z (v.val.val (meridian 𝕜 x w t)) ^ i ∂uniform _) / _ - 1 = _
  simp_rw [ev,e]
  exact centered_sum p s t i

theorem real_latitude (p : Plan) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (b : OrthonormalBasis (Fin p.d) ℝ H) (he : p.n = 2)
    {x z r : H} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1)
    {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ p.j) :
    average ℝ x (fun y => height ℝ z y ^ i) r / mass p i 0 - 1 =
      latitudeSum i (height ℝ x z) (kernel p (height ℝ x r)) :=
  latitude_power p b (by rw [he];exact Dirichlet.real_shape) (real_circular p he) hx hz hr hi hj

theorem complex_latitude (p : Plan) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (b : OrthonormalBasis (Fin p.d) ℂ H) (he : p.n = 1)
    {x z r : H} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1)
    {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ p.j) :
    average ℂ x (fun y => height ℂ z y ^ i) r / mass p i 0 - 1 =
      latitudeSum i (height ℂ x z) (kernel p (height ℂ x r)) :=
  latitude_power p b (by rw [he];exact Dirichlet.complex_shape) (complex_circular p he) hx hz hr hi hj

end ProjectiveMomentLifting.PlaneMoments
