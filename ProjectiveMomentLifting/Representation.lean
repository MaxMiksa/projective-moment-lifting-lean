import ProjectiveMomentLifting.Transfer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace ProjectiveMomentLifting.Representation
open MeasureTheory Positive
open scoped ComplexConjugate

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y
local notation "D" => (Module.finrank 𝕜 E : ℝ)

def weighted (f : E → ℝ) (y : E) : E →L[𝕜] E :=
  (f y : 𝕜) • (innerSL 𝕜 y).smulRight y

theorem weighted_apply (f : E → ℝ) (y x : E) :
    weighted (𝕜 := 𝕜) f y x = ((f y : 𝕜) * ⟪y, x⟫) • y := by
  simp [weighted, smul_smul]

theorem weighted_symmetric (f : E → ℝ) (y : E) :
    (weighted (𝕜 := 𝕜) f y).toLinearMap.IsSymmetric := by
  intro x z
  change ⟪weighted (𝕜 := 𝕜) f y x, z⟫ = ⟪x, weighted (𝕜 := 𝕜) f y z⟫
  rw [weighted_apply, weighted_apply, inner_smul_left, inner_smul_right,
    map_mul, RCLike.conj_ofReal, inner_conj_symm]
  ring

theorem weighted_quad (f : E → ℝ) (y x : E) :
    quad (weighted (𝕜 := 𝕜) f y) x = ‖⟪x, y⟫‖^2 * f y := by
  rw [quad_right, weighted_apply, inner_smul_right, mul_assoc,
    RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm, norm_mul,
    norm_inner_symm (𝕜 := 𝕜) y x, pow_two, mul_comm]

section Integration
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {f : E → ℝ}

theorem weighted_integrable [FiniteDimensional 𝕜 E] [IsFiniteMeasure μ]
    (hf : AEStronglyMeasurable f μ) (hs : ∀ᵐ y ∂μ, ‖y‖ = 1)
    {C : ℝ} (hb : ∀ᵐ y ∂μ, |f y| ≤ C) :
    Integrable (weighted (𝕜 := 𝕜) f) μ := by
  letI : ProperSpace E := FiniteDimensional.proper 𝕜 E
  have hc : Continuous (fun y : E => (innerSL 𝕜 y).smulRight y) :=
    ((ContinuousLinearMap.smulRightL 𝕜 E E).continuous.comp
      (innerSL 𝕜 (E := E)).continuous).clm_apply continuous_id
  have hm : AEStronglyMeasurable (fun y => (f y : 𝕜)) μ :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable hf
  apply (integrable_const C).mono' (hm.smul hc.aestronglyMeasurable)
  filter_upwards [hs, hb] with y hy h
  change ‖weighted (𝕜 := 𝕜) f y‖ ≤ C
  refine (norm_smul_le (f y : 𝕜) ((innerSL 𝕜 y).smulRight y)).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, hy,
    RCLike.norm_ofReal, one_mul, mul_one]
  exact h

omit [BorelSpace E] in
theorem moment_operator [CompleteSpace E]
    (hi : Integrable (weighted (𝕜 := 𝕜) f) μ) :
    ∃ T : E →L[𝕜] E, T.toLinearMap.IsSymmetric ∧
      ∀ x, quad T x = ∫ y, ‖⟪x, y⟫‖^2 * f y ∂μ := by
  letI := NormedSpace.restrictScalars ℝ 𝕜 (E →L[𝕜] E)
  let T : E →L[𝕜] E := ∫ y, weighted (𝕜 := 𝕜) f y ∂μ
  let L (x z : E) := (innerSL 𝕜 x).comp (ContinuousLinearMap.apply 𝕜 E z)
  have hel (x z : E) : ⟪x, T z⟫ = ∫ y, ⟪x, weighted (𝕜 := 𝕜) f y z⟫ ∂μ :=
    ((L x z).integral_comp_comm hi).symm
  refine ⟨T, ?_, ?_⟩
  · intro x z
    change ⟪T x, z⟫ = ⟪x, T z⟫
    rw [← inner_conj_symm, hel, hel, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with y
    rw [inner_conj_symm]
    exact weighted_symmetric (𝕜 := 𝕜) f y x z
  · intro x
    rw [quad_right, hel]
    have hint : Integrable (fun y => ⟪x, weighted (𝕜 := 𝕜) f y x⟫) μ :=
      (L x x).integrable_comp hi
    rw [← integral_re hint]
    apply integral_congr_ae
    filter_upwards with y
    exact (quad_right _ _).symm.trans (weighted_quad (𝕜 := 𝕜) f y x)

end Integration

/-- Real affine combinations preserve symmetry over either scalar field. -/
theorem affine (T : E →L[𝕜] E) (hT : T.toLinearMap.IsSymmetric) (a b : ℝ) :
    ∃ A : E →L[𝕜] E, A.toLinearMap.IsSymmetric ∧
      ∀ x, ‖x‖ = 1 → quad A x = a * quad T x - b := by
  let A := (a : 𝕜) • T - (b : 𝕜) • ContinuousLinearMap.id 𝕜 E
  have hA (x : E) : A x = (a : 𝕜) • T x - (b : 𝕜) • x := rfl
  refine ⟨A, ?_, ?_⟩
  · intro x z
    change ⟪A x, z⟫ = ⟪x, A z⟫
    have hs : ⟪T x, z⟫ = ⟪x, T z⟫ := hT x z
    rw [hA, hA, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, RCLike.conj_ofReal, RCLike.conj_ofReal, hs]
  · intro x hx
    rw [quad_right, quad_right, hA, inner_sub_right, inner_smul_right, inner_smul_right,
      map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K, hx]
    simp

theorem exists_representation [FiniteDimensional 𝕜 E] (n : ℕ)
    {μ : @Measure E (borel E)} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf : @Measurable E ℝ (borel E) _ f)
    (hb : ∃ C : ℝ, ∀ y, ‖y‖ = 1 → |f y| ≤ C)
    (hs : ∀ᵐ y ∂μ, ‖y‖ = 1) :
    ∃ A : E →L[𝕜] E, A.toLinearMap.IsSymmetric ∧
      ∀ x, ‖x‖ = 1 → quad A x =
        D * ((D * (1 / (n:ℝ)) + 1) * (∫ y, ‖⟪x, y⟫‖^2 * f y ∂μ) -
          (1 / (n:ℝ)) * (∫ y, (1:ℝ) * f y ∂μ)) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  obtain ⟨C, hC⟩ := hb
  have hi := weighted_integrable (𝕜 := 𝕜) hf.aestronglyMeasurable hs
    (C := C) (hs.mono fun y hy => hC y hy)
  obtain ⟨T, hT, hq⟩ := moment_operator hi
  obtain ⟨A, hA, ha⟩ := affine T hT (D * (D * (1 / (n:ℝ)) + 1))
    (D * ((1 / (n:ℝ)) * (∫ y, (1:ℝ) * f y ∂μ)))
  refine ⟨A, hA, fun x hx => ?_⟩
  rw [ha x hx, hq]
  ring


/-- Only the restriction to the sphere needs to be Borel. Values elsewhere
are immaterial because the probability is concentrated on the sphere. -/
theorem sphere_representation [FiniteDimensional 𝕜 E] (n : ℕ)
    {μ : @Measure E (borel E)} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf : @Measurable {y : E // ‖y‖ = 1} ℝ (borel _) _ (fun y => f y))
    (hb : ∃ C : ℝ, ∀ y, ‖y‖ = 1 → |f y| ≤ C)
    (hs : ∀ᵐ y ∂μ, ‖y‖ = 1) :
    ∃ A : E →L[𝕜] E, A.toLinearMap.IsSymmetric ∧
      ∀ x, ‖x‖ = 1 → quad A x =
        D * ((D * (1 / (n:ℝ)) + 1) * (∫ y, ‖⟪x, y⟫‖^2 * f y ∂μ) -
          (1 / (n:ℝ)) * (∫ y, (1:ℝ) * f y ∂μ)) := by
  classical
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let S : Set E := {y | ‖y‖ = 1}
  have hS : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hmeas : Measurable (fun y : S => f y) := by
    change @Measurable S ℝ (borel S) _ (fun y => f y) at hf
    rw [← (show (inferInstance : MeasurableSpace S) = borel S from BorelSpace.measurable_eq)] at hf
    exact hf
  let F := fun y : E => if y ∈ S then f y else 0
  have hF : Measurable F := by
    have hz : Measurable (fun _ : (Sᶜ : Set E) => (0:ℝ)) := measurable_const
    simpa [F] using hmeas.dite hz hS
  have hEq : ∀ y, ‖y‖ = 1 → F y = f y := fun y hy => if_pos (show y ∈ S from hy)
  obtain ⟨C,hC⟩ := hb
  obtain ⟨A,hA,hq⟩ := exists_representation (𝕜 := 𝕜) n hF
    ⟨C, fun y hy => by rw [hEq y hy]; exact hC y hy⟩ hs
  have he (w : E → ℝ) : (∫ y, w y * F y ∂μ) = ∫ y, w y * f y ∂μ :=
    integral_congr_ae (hs.mono fun y hy => congrArg (w y * ·) (hEq y hy))
  refine ⟨A,hA,fun x hx => ?_⟩
  rw [hq x hx, he (fun y => ‖⟪x, y⟫‖^2), he (fun _ => 1)]


open Transfer Grouped

/-- Build the transfer data from the geometric inputs without assuming
the existence of a representing operator. -/
theorem laws [FiniteDimensional 𝕜 E] (n : ℕ)
    {μ : @Measure E (borel E)} [IsProbabilityMeasure μ] [NoAtoms μ] {f : E → ℝ}
    (hf : @Measurable {y : E // ‖y‖ = 1} ℝ (borel _) _ (fun y => f y))
    (hb : ∃ C : ℝ, ∀ y, ‖y‖ = 1 → |f y| ≤ C)
    (hs : ∀ᵐ y ∂μ, ‖y‖ = 1)
    (ray : E → E)
    (hr : ∀ y, ‖y‖ = 1 → ‖ray y‖ = 1 ∧ ∃ z : 𝕜, ray y = z • y)
    (he : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ray y = ray x → ∃ z : 𝕜, x = z • y)
    (hm : ∀ (p : Plan), p.d = Module.finrank 𝕜 E → p.n = n → p.r = 0 →
      ∀ x, ‖x‖ = 1 → ∃ eq : ℝ,
        basisMean 𝕜 (pinned ray f x) (f x + (D - 1) * eq) ∧
        basisMean 𝕜 (pinned ray f x) (D * ∫ y, (1:ℝ) * pin f (ray x) (f x) y ∂μ) ∧
        basisMean 𝕜 (pinned ray f x) ((p.z:ℝ) * eq + D * p.j *
          ∫ y, ‖⟪x, y⟫‖^2 * pin f (ray x) (f x) y ∂μ)) :
    Nonempty (Laws 𝕜 n f) := by
  obtain ⟨A, hA, hq⟩ := sphere_representation (𝕜 := 𝕜) n hf hb hs
  exact ⟨⟨ray, hr, he, μ, inferInstance, A, hA, hq, hm⟩⟩

end ProjectiveMomentLifting.Representation
