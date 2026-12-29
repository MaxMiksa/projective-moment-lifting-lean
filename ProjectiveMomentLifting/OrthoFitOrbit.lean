import ProjectiveMomentLifting.OrbitLaw

/-! The concrete orbit construction with the trace identity retained. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoFit
open MeasureTheory Haar OrbitLaw Quotient Finite

def Fits (K : Type*) [RCLike K] (d : ℕ) (U V : ℝ) : Prop :=
  0 ≤ U ∧ U ≤ 4 ∧ 0 ≤ V ∧ ∀ (f : Vec K d → ℝ), BorelRay f → ∀ R : ℝ, 0 ≤ R →
    (∀ M, Quotient.Basis M → |∑ i, f (M i)| ≤ R) →
    U*R ∈ Errors f ∧ ∃ A : Square K d, |∑ i, RCLike.re (A i i)| ≤ R ∧
      ∀ x, UnitVec x → |f x - Q A x| ≤ V*R

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]
local notation "ip" => @inner 𝕜 E _
variable {d : ℕ} (b : OrthonormalBasis (Fin d) 𝕜 E)

set_option maxHeartbeats 1600000

include b in
theorem traced_data {n : ℕ} (hd : Module.finrank 𝕜 E = d) (hd2 : 2 ≤ d)
    (hl : AxisLaw 𝕜 E n) {g : Vec 𝕜 d → ℝ} (hg : Finite.BorelRay g) :
    ∃ o : FullOrbit g n, (∑ i, RCLike.re (o.A i i)) = o.m := by
  classical
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := borel (Vec 𝕜 d)
  letI : BorelSpace (Vec 𝕜 d) := ⟨rfl⟩
  obtain ⟨mg,⟨C,hC₀⟩,phase⟩ := hg
  let S : Set (Vec 𝕜 d) := {x | UnitVec x}
  have ms : MeasurableSet S := by
    exact (isClosed_eq (continuous_finset_sum _ fun i _ =>
      (continuous_apply i).norm.pow 2) continuous_const).measurableSet
  let f := S.indicator g
  have hf : Measurable f := (show Measurable g from mg).indicator ms
  have heq (x) (hx : UnitVec x) : f x = g x := Set.indicator_of_mem (show x ∈ S from hx) g
  have hb (x) : |f x| ≤ |C| := by
    by_cases hx : x ∈ S
    · rw [heq x hx]
      exact (hC₀ x hx).trans (le_abs_self _)
    rw [show f x = 0 by simp [f,hx],abs_zero]
    exact abs_nonneg _
  have hp : Phase f 𝕜 := by
    intro z hz x
    have h : z • x ∈ S ↔ x ∈ S := by
      simp [S,UnitVec,Pi.smul_apply,norm_smul,hz]
    by_cases hx : x ∈ S
    · rw [heq _ (h.mpr hx),heq _ hx]
      exact phase x hx z hz
    simp [f,Set.indicator,h,hx]
  obtain ⟨a,ha,hβ⟩ := hl
  let μ := sphere 𝕜 a
  let F := f ∘ coords b
  have hm : Measurable F := (show Measurable f from hf).comp
    (show Continuous (coords b) from continuous_pi fun i =>
      continuous_const.inner continuous_id).measurable
  have hF : Phase F 𝕜 := by
    intro z hz y
    have he : coords b (z • y) = z • coords b y := by
      funext i
      exact inner_smul_right _ _ _
    exact (congrArg f he).trans (hp z hz _)
  have hC (y) : |F y| ≤ |C| := hb _
  have hi := Representation.weighted_integrable (𝕜 := 𝕜)
    hm.aestronglyMeasurable (support (𝕜 := 𝕜) ha) (Filter.Eventually.of_forall hC)
  obtain ⟨T,hT,hq⟩ := Representation.moment_operator hi
  obtain ⟨A,hA,hA'⟩ := matrix_representation b T hT
  have hd' : 2 ≤ Module.finrank 𝕜 E := by omega
  have hex (y : E) : ∃ w : E, ‖y‖ = 1 → ‖w‖ = 1 ∧ ip y w = 0 := by
    by_cases hy : ‖y‖ = 1
    · obtain ⟨w,hw,ho⟩ := perpendicular hd' hy
      exact ⟨w,fun _ => ⟨hw,ho⟩⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose W hW using hex
  let H := fun x => profile 𝕜 (realize b x) (W (realize b x)) F
  have he (x) (hx : UnitVec x) :
      μ.map (height 𝕜 (realize b x)) = Beta.base d (1/(n:ℝ)) := by
    rw [one_axis ha (realize_unit b hx)]
    rw [hd] at hβ
    exact hβ
  refine ⟨{ h := H
            measurable := fun x _ => profile_measurable _ _ hm
            bounded := fun x _ => ⟨|C|,fun t _ => profile_bound _ _ hC t⟩
            bounded_all := ⟨|C|,fun x t => profile_bound _ _ hC t⟩
            m := ∫ y, F y ∂μ
            A := A
            matrix := hA
            mean := ?_
            moment := ?_
            axis := ?_
            haar := ?_
            mixture := ?_
            simplex := ?_ }, ?_⟩
  · intro x hx
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    have h := disintegrate hy hw ho ha hF hm hC (b := fun _ => 1)
      measurable_const (B := 1) (fun _ _ => by simp)
    rw [← he x hx]
    simpa only [one_mul] using h
  · intro x hx
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    rw [← he x hx,hA',hq]
    exact disintegrate hy hw ho ha hF hm hC (b := fun t => t) measurable_id
      (B := 1) (fun t ht => by rw [abs_of_nonneg ht.1]; exact ht.2)
  · intro x hx
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    have h := axis_basis hy hw ho hF hm hC ⟨0,by omega⟩
    rw [show F (realize b x) = g x from (congrArg f (coords_realize b x)).trans (heq x hx),hd] at h
    exact average_congr heq (coord_average b hd hf h)
  · have h := haar_basis (𝕜 := 𝕜) ha hm hC
    rw [hd] at h
    exact average_congr heq (coord_average b hd hf h)
  · intro p hpd _ x hx
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    have h := grouped_remainder hy hw ho hF hm hC p (hpd.trans hd.symm)
    rw [hd] at h
    exact average_congr heq (coord_average b hd hf h)
  · intro x hx Ω mΩ ν hν q mq nq sq
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    let e := finCongr hd
    have h := basis_marginals (ν := ν) hy hw ho hF hm hC
      (fun a i => q a (e i)) (fun i => (measurable_pi_apply _).comp mq)
      (fun a i => nq _ _) (fun a => (Equiv.sum_comp e (q a)).trans (sq a))
    rw [← Equiv.sum_comp e (fun j => ∫ a, H x (q a j) ∂ν)]
    exact average_congr heq (coord_average b hd hf h)
  · change (∑ i, RCLike.re (A i i)) = ∫ y, F y ∂μ
    have diag (i : Fin d) : RCLike.re (A i i) =
        ∫ y, height 𝕜 (b i) y * F y ∂μ := by
      let e : Vec 𝕜 d := fun j => if j = i then 1 else 0
      have h₁ : realize b e = b i := by simp [realize,e,ite_smul]
      have h₂ : Q A e = RCLike.re (A i i) := by simp [Q,e,mul_ite,ite_mul]
      rw [← h₂,hA',h₁,hq]
      rfl
    have hj (i : Fin d) (_ : i ∈ Finset.univ) :
        Integrable (fun y => height 𝕜 (b i) y * F y) μ := by
      apply (integrable_const |C|).mono'
        (((height_cont (𝕜 := 𝕜) (b i)).measurable.mul hm).aestronglyMeasurable)
      filter_upwards [support (𝕜 := 𝕜) ha] with y hy
      have h := height_mem (𝕜 := 𝕜) (b.norm_eq_one i) hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (hC y)
    simp_rw [diag]
    rw [← integral_finset_sum _ hj]
    apply integral_congr_ae
    filter_upwards [support (𝕜 := 𝕜) ha] with y hy
    rw [← Finset.sum_mul]
    simp only [height,b.sum_sq_norm_inner,hy,one_pow,one_mul]

theorem traced_orbit {n : ℕ} (hd : 2 ≤ d) (hn : GammaRatio.shape 𝕜 = 1 / (n : ℝ))
    (f : Vec 𝕜 d → ℝ) (hf : BorelRay f) :
    ∃ o : FullOrbit f n, (∑ i, RCLike.re (o.A i i)) = o.m := by
  have h : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) = d := finrank_euclideanSpace_fin
  exact traced_data (EuclideanSpace.basisFun _ 𝕜) h hd
    (Dirichlet.axis (by rw [h];exact hd) hn) hf

end ProjectiveMomentLifting.OrthoFit
