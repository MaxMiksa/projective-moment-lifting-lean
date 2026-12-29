import ProjectiveMomentLifting.PlaneMomentsArc
import ProjectiveMomentLifting.PlaneMomentsCoefficient

/-! Integrate the derivative along a random arc, then average over the axes. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
local notation "ip" => @inner 𝕜 E _

theorem endpoints {g v : Ω → ℝ → E} (hg : ∀ ω, Continuous (g ω))
    (hv : ∀ ω, Continuous (v ω))
    (h : ∀ ω x t, HasDerivAt (fun s => ip x (g ω s)) ((Real.pi/2) • ip x (v ω t)) t)
    (i : ℕ) (x : E)
    (h₀ : Integrable (fun ω => height 𝕜 x (g ω 0)^i) ν)
    (h₁ : Integrable (fun ω => height 𝕜 x (g ω 1)^i) ν)
    (hs : Integrable (fun z : Ω × ℝ => slope 𝕜 i (g z.1 z.2) (v z.1 z.2) x)
      (ν.prod angleLaw)) :
    (∫ ω, height 𝕜 x (g ω 0)^i ∂ν) - (∫ ω, height 𝕜 x (g ω 1)^i ∂ν) =
      -(Real.pi/2)*(2*i) *
        ∫ z, slope 𝕜 i (g z.1 z.2) (v z.1 z.2) x ∂ν.prod angleLaw := by
  rw [← integral_sub h₀ h₁,integral_prod _ hs,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => arc (hg ω) (hv ω) (h ω) i x)

variable [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

theorem wave_arc (p : Plan) (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    {g v : Ω → ℝ → E} (hg : ∀ ω, Continuous (g ω)) (hv : ∀ ω, Continuous (v ω))
    (h : ∀ ω x t, HasDerivAt (fun s => ip x (g ω s)) ((Real.pi/2) • ip x (v ω t)) t)
    (i : ℕ) {y : E} {a : ℝ} (ha : 0 < a)
    (h₀ : ∀ x : E, ‖x‖ = 1 → Integrable (fun ω => height 𝕜 x (g ω 0)^i) ν ∧
      (∫ ω, height 𝕜 x (g ω 0)^i ∂ν) = (radial a i / mass p i 0)*height 𝕜 x y ^ i)
    (h₁ : ∀ x : E, ‖x‖ = 1 → Integrable (fun ω => height 𝕜 x (g ω 1)^i) ν ∧
      (∫ ω, height 𝕜 x (g ω 1)^i ∂ν) = radial a i)
    (hu : Integrable (fun z : E × Ω × ℝ => slope 𝕜 i (g z.2.1 z.2.2)
      (v z.2.1 z.2.2) z.1) (μ.prod (ν.prod angleLaw))) :
    wave 𝕜 p μ i 0 y = -(Real.pi/2)*(2*i/radial a i) *
      ∫ z, velocity 𝕜 μ i (g z.1 z.2,v z.1 z.2) ∂ν.prod angleLaw := by
  let F (x : E) (z : Ω × ℝ) := slope 𝕜 i (g z.1 z.2) (v z.1 z.2) x
  have he : (fun x => radial a i / mass p i 0 * height 𝕜 x y ^ i - radial a i) =ᵐ[μ]
      fun x => -(Real.pi/2)*(2*i) * ∫ z, F x z ∂ν.prod angleLaw := by
    filter_upwards [hs,hu.prod_right_ae] with x hx hF
    rw [← (h₀ x hx).2,← (h₁ x hx).2]
    exact endpoints hg hv h i x (h₀ x hx).1 (h₁ x hx).1 hF
  have hi := (sphere_integrable (𝕜 := 𝕜) hs
    (show Continuous (fun x => height 𝕜 x y ^ i) from
      ((continuous_id.inner continuous_const).norm.pow 2).pow i)).const_mul (radial a i / mass p i 0)
  have ht := integral_congr_ae he
  rw [integral_sub hi (integrable_const _),integral_const_mul,integral_const_mul,
    integral_integral_swap (f := F) hu] at ht
  rw [show (∫ _ : E, radial a i ∂μ) = radial a i by simp] at ht
  simp only [wave,HigherBeta.monomial,pow_zero,mul_one]
  change _ = _ * ∫ z, ∫ x, F x z ∂μ ∂ν.prod angleLaw
  apply mul_left_cancel₀ (radial_pos ha i).ne'
  calc
    _ = radial a i / mass p i 0 * (∫ x, height 𝕜 x y ^ i ∂μ) - radial a i := by ring
    _ = _ := by rw [ht]; field_simp [(radial_pos ha i).ne']; ring

end ProjectiveMomentLifting.PlaneMoments
