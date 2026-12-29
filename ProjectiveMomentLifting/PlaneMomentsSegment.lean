import ProjectiveMomentLifting.PlaneMomentsSegmentCore

/-! The fourth power of a wave increment along an arc is controlled by
the average fourth power of the angular velocity. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]

theorem angle_integrable {f : ℝ → ℝ} (hf : Continuous f) : Integrable f angleLaw :=
  (hf.intervalIntegrable 0 1).1.mono_set (by simp)

theorem segment_identity (p : Plan) {μ : Measure E} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ r ∂μ, ‖r‖ = 1) (i : ℕ) (x w : E) (θ : ℝ) :
    wave 𝕜 p μ i 0 x - wave 𝕜 p μ i 0 (point 𝕜 x w θ) =
      -(θ * (2*i) / mass p i 0) *
      ∫ t, velocity 𝕜 μ i (point 𝕜 x w (t*θ),speed 𝕜 x w (t*θ)) ∂angleLaw := by
  letI := FiniteDimensional.proper 𝕜 E
  let P (t : ℝ) := point 𝕜 x w (t*θ)
  let V (t : ℝ) := speed 𝕜 x w (t*θ)
  let F (r : E) (t : ℝ) := slope 𝕜 i (P t) (V t) r
  have hp : Continuous P := by unfold P point; fun_prop
  have hv : Continuous V := by unfold V speed; fun_prop
  have hF : Continuous (Function.uncurry F) :=
    (slope_cont 𝕜 i).comp (((hp.comp continuous_snd).prodMk
      (hv.comp continuous_snd)).prodMk continuous_fst)
  have hu : Integrable (Function.uncurry F) (μ.prod angleLaw) := by
    obtain ⟨M,hM⟩ := ((isCompact_sphere (0:E) 1).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hF.continuousOn
    apply (integrable_const M).mono' hF.measurable.aestronglyMeasurable
    have ht : ∀ᵐ t ∂angleLaw, t ∈ Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz ht'
    exact hM z ⟨by simpa using hz,Set.Ioc_subset_Icc_self ht'⟩
  have he (r : E) :
      θ * (2*i) * (∫ t, F r t ∂angleLaw) =
        height 𝕜 r (point 𝕜 x w θ) ^ i - height 𝕜 r x ^ i := by
    have hf : Continuous (F r) := hF.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := 1) (fun t _ => segment_deriv 𝕜 x w r θ t i)
      ((continuous_const.mul hf).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one,integral_const_mul,one_mul,zero_mul,
      show point 𝕜 x w 0 = x by simp [point]] at h
    exact h
  have hi (y : E) : Integrable (fun r => height 𝕜 r y ^ i) μ :=
    sphere_integrable (𝕜 := 𝕜) hs (((continuous_id.inner continuous_const).norm.pow 2).pow i)
  have h := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall he)
  rw [integral_const_mul,integral_integral_swap hu,integral_sub (hi _) (hi _)] at h
  simp only [wave,HigherBeta.monomial,pow_zero,mul_one]
  change _ = _ * (∫ t, ∫ r, F r t ∂μ ∂angleLaw)
  rw [neg_mul,div_mul_eq_mul_div,h]
  ring

theorem segment (p : Plan) {μ : Measure E} [IsProbabilityMeasure μ] (hs : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (i : ℕ) (x w : E) {θ : ℝ} (hθ : 0 ≤ θ) (hu : θ ≤ Real.pi/2) :
    (wave 𝕜 p μ i 0 x - wave 𝕜 p μ i 0 (point 𝕜 x w θ))^4 ≤
      (Real.pi/2 * (2*i) / mass p i 0)^4 *
      ∫ t, velocity 𝕜 μ i (point 𝕜 x w (t*θ),speed 𝕜 x w (t*θ)) ^ 4 ∂angleLaw := by
  let f (t : ℝ) := velocity 𝕜 μ i (point 𝕜 x w (t*θ),speed 𝕜 x w (t*θ))
  have hf : Continuous f := (velocity_cont 𝕜 hs i).comp (by unfold point speed; fun_prop)
  rw [segment_identity p hs i x w θ,mul_pow,show (-(θ * (2*i) / mass p i 0))^4 =
    (θ * (2*i) / mass p i 0)^4 by ring]
  have hm := mass_pos p i 0
  refine mul_le_mul ?_ (fourth_average (angle_integrable hf) (angle_integrable (hf.pow 4)))
    (by positivity) (by positivity)
  gcongr

end ProjectiveMomentLifting.PlaneMoments
