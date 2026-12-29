import ProjectiveMomentLifting.HigherLiftRow

/-! The half-angle row reduces to a single scalar integral, independent
of the observable and the distribution of axes. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open PlaneBudget HigherBeta PlaneMoments
variable (p : Plan) {x z : E}

theorem mix_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (i : ℕ) (g : ℕ → ℕ → Ω → ℝ) (hi : ∀ k l, Integrable (g k l) ν) :
    (∫ x, mix i (fun k l => g k l x) ∂ν) =
      mix i (fun k l => ∫ x, g k l x ∂ν) := by
  unfold mix
  rw [integral_div,integral_finset_sum _ (fun k _ =>
    (hi k (i-k)).const_mul (i.choose k:ℝ))]
  simp_rw [integral_const_mul]

theorem mix_mul (i : ℕ) (c : ℝ) (g : ℕ → ℕ → ℝ) :
    c * mix i g = mix i (fun k l => c * g k l) := by
  unfold mix
  rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [mul_left_comm c]

def HalfAngle (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] (p : Plan) :=
  ∀ (x z r : E), ‖x‖ = 1 → ‖z‖ = 1 → ‖r‖ = 1 → height 𝕜 x z = 1/2 →
    ∀ i, 2 ≤ i → i ≤ p.j →
      average 𝕜 x (fun y => height 𝕜 z y ^ i) r / mass p i 0 - 1 =
        mix i (fun k l => monomial k l (height 𝕜 x r) / mass p k l - 1)

set_option maxHeartbeats 800000 in
theorem half_wave (h : HalfAngle 𝕜 E p) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (he : height 𝕜 x z = 1/2) (hs : ∀ᵐ r ∂μ, ‖r‖ = 1)
    {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ p.j) (u : G) :
    (∫ v : fixer 𝕜 x, wave 𝕜 p μ i 0 (u.val ((v⁻¹).val.val z)) ∂uniform (fixer 𝕜 x)) =
      mix i (fun k l => wave 𝕜 p μ k l (u.val x)) := by
  rw [rotated_wave p x hz hs i u]
  let A := fun r => average 𝕜 x (fun y => height 𝕜 z y ^ i) ((u⁻¹).val r)
  have ha : Integrable A μ := by
    have hm := (average_measurable (𝕜 := 𝕜) x ((height_cont (𝕜 := 𝕜) z).measurable.pow_const i)).comp
      (u⁻¹).val.continuous.measurable
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [hs] with r hr
    apply abs_mean
    filter_upwards with v
    have hr' : ‖v.val.val ((u⁻¹).val r)‖ = 1 := by simp [unitary.norm_map,hr]
    simpa [monomial] using bound_monomial i 0 (height_mem (𝕜 := 𝕜) hz hr')
  let g := fun k l r => monomial k l (height 𝕜 r (u.val x)) / mass p k l - 1
  have hg (k l : ℕ) : Integrable (fun r => monomial k l (height 𝕜 r (u.val x))) μ := by
    have hm : Continuous (fun r => height 𝕜 r (u.val x)) := (continuous_id.inner continuous_const).norm.pow 2
    apply (integrable_const (1:ℝ)).mono' ((measurable_monomial k l).comp hm.measurable).aestronglyMeasurable
    filter_upwards [hs] with r hr
    exact bound_monomial k l (height_mem hr ((unitary.norm_map u _).trans hx))
  have hgi (k l) : Integrable (g k l) μ := ((hg k l).div_const _).sub (integrable_const _)
  have eq (k l) : wave 𝕜 p μ k l (u.val x) = ∫ r, g k l r ∂μ := by
    unfold wave g
    rw [integral_sub ((hg k l).div_const _) (integrable_const _),integral_div]
    simp
  simp_rw [eq]
  rw [← mix_integral i g hgi]
  calc
    _ = ∫ r, A r / mass p i 0 - 1 ∂μ := by
      rw [integral_sub (ha.div_const _) (integrable_const _),integral_div]
      simp [A]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hs] with r hr
      unfold g
      simp_rw [pull_height u]
      exact h x z _ hx hz ((unitary.norm_map _ r).trans hr) he i hi hj

theorem half_pairing (h : HalfAngle 𝕜 E p) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (he : height 𝕜 x z = 1/2) (hs : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (hf : Measurable f) (hc : ∀ y, |f y| ≤ C) {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ p.j) :
    pairing 𝕜 x z f (wave 𝕜 p μ i 0) =
      mix i (fun k l => pairing 𝕜 x x f (wave 𝕜 p μ k l)) := by
  rw [stabilize x hz hf hc (wave_meas p μ i 0) (wave_bound p hs i 0)]
  let g := fun k l (u : G) => f (u.val x) * wave 𝕜 p μ k l (u.val x)
  have hg (k l) : Integrable (g k l) (uniform G) := by
    have hm := (hf.mul (wave_meas (𝕜 := 𝕜) p μ k l)).comp (eval_cont (𝕜 := 𝕜) x).measurable
    apply bounded_integral hm (C := C*(1 / mass p k l + 1))
    intro u
    rw [Function.comp_apply,abs_mul]
    exact mul_le_mul (hc _) (wave_bound p hs k l _ ((unitary.norm_map u _).trans hx))
      (abs_nonneg _) ((abs_nonneg _).trans (hc x))
  refine Eq.trans ?_ (mix_integral i g hg)
  apply integral_congr_ae
  filter_upwards with u
  rw [half_wave p h hx hz he hs hi hj u,mix_mul]

end ProjectiveMomentLifting.HigherLift
