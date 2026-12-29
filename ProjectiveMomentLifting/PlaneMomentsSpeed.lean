import ProjectiveMomentLifting.PlaneMomentsSlope

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
local notation "ip" => @inner 𝕜 E _

variable (𝕜) in
theorem represent_slope (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) (i : ℕ) (g : E) :
    ∃ w : E, ∀ v : E, (∫ x, slope 𝕜 i g v x ∂μ) = RCLike.re (ip w v) := by
  letI := FiniteDimensional.proper 𝕜 E
  letI := NormedSpace.restrictScalars ℝ 𝕜 E
  let F (x : E) := ((‖ip x g‖^(2*(i-1)) : ℝ) : 𝕜) * ip x g
  let W (x : E) := F x • x
  have ht : Continuous (fun x => ip x g) := continuous_id.inner continuous_const
  have hw : Continuous W :=
    ((RCLike.continuous_ofReal.comp (ht.norm.pow _)).mul ht).smul continuous_id
  have hi : Integrable W μ := by
    obtain ⟨B,hB⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hw.continuousOn
    apply (integrable_const B).mono' hw.measurable.aestronglyMeasurable
    filter_upwards [hs] with x hx
    exact hB x (by simpa using hx)
  refine ⟨∫ x, W x ∂μ, fun v => ?_⟩
  have he : ip v (∫ x, W x ∂μ) = ∫ x, ip v (W x) ∂μ :=
    ((innerSL 𝕜 v).integral_comp_comm hi).symm
  have ha : Integrable (fun x => ip v (W x)) μ := (innerSL 𝕜 v).integrable_comp hi
  rw [inner_re_symm,he,← integral_re ha]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_re_symm]
  simp only [W,inner_smul_left,F,map_mul,RCLike.conj_ofReal,mul_assoc,RCLike.re_ofReal_mul,slope]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem maximizing {w : E} (hw : w ≠ 0) :
    ∃ v : E, ‖v‖ = 1 ∧ RCLike.re (ip w v) = ‖w‖ := by
  have hn := norm_ne_zero_iff.mpr hw
  refine ⟨((‖w‖:𝕜)⁻¹) • w,?_,?_⟩
  · simp [norm_smul,inv_mul_cancel₀ hn]
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K,sq,← mul_assoc,
    inv_mul_cancel₀ (by simpa using hn),one_mul,RCLike.ofReal_re]

theorem speed_fourth {d : ℝ} (hd : 0 < d)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hiso : ∀ v : E, ‖v‖ = 1 → d*(∫ x, height 𝕜 x v ∂μ) = 1)
    {i : ℕ} (hi : 1 ≤ i) {γ : Measure E}
    (hγ : ∀ w : E, (∫ v, RCLike.re (ip w v)^4 ∂γ) = 3*‖w‖^4) (g : E) :
    d^2 * (∫ v, (∫ x, slope 𝕜 i g v x ∂μ)^4 ∂γ) ≤
      3 * ∫ x, height 𝕜 x g ^ (4*i-2) ∂μ := by
  obtain ⟨w,hw⟩ := represent_slope 𝕜 hs i g
  simp_rw [hw,hγ]
  by_cases hz : w = 0
  · rw [hz,norm_zero,zero_pow (by decide : 4 ≠ 0),mul_zero,mul_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg fun x => by unfold height; positivity)
  obtain ⟨v,hv,he⟩ := maximizing (𝕜 := 𝕜) hz
  have h := isotropic_slope hd hs hiso hi g v hv
  rw [hw,he] at h
  linarith

end ProjectiveMomentLifting.PlaneMoments
