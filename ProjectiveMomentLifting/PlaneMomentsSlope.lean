import ProjectiveMomentLifting.PlaneMomentsGradient
import ProjectiveMomentLifting.PlaneMomentsRadial

/-! Directional derivative of a homogeneous moment and the effect of isotropy. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
local notation "ip" => @inner 𝕜 E _

def slope (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (i : ℕ) (g v x : E) :=
  ‖@inner 𝕜 E _ x g‖^(2*(i-1)) *
    RCLike.re (conj (@inner 𝕜 E _ x g) * @inner 𝕜 E _ x v)

omit [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] in
theorem slope_bound {i : ℕ} (hi : 1 ≤ i) (g v x : E) :
    |slope 𝕜 i g v x| ≤ |‖ip x g‖^(2*i-1) * ‖ip x v‖| := by
  unfold slope
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖ip x g‖^(2*(i-1))),
    abs_of_nonneg (by positivity : 0 ≤ ‖ip x g‖^(2*i-1) * ‖ip x v‖)]
  refine (mul_le_mul_of_nonneg_left (RCLike.abs_re_le_norm _) (by positivity)).trans ?_
  rw [norm_mul,RCLike.norm_conj,← mul_assoc,← pow_succ,show 2*(i-1)+1 = 2*i-1 by omega]

include 𝕜 in
theorem sphere_integrable (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) {f : E → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  letI := FiniteDimensional.proper 𝕜 E
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const B).mono' hf.measurable.aestronglyMeasurable
  filter_upwards [hs] with x hx
  exact hB x (by simpa using hx)

theorem isotropic_slope {d : ℝ} (hd : 0 < d)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hiso : ∀ v : E, ‖v‖ = 1 → d*(∫ x, height 𝕜 x v ∂μ) = 1)
    {i : ℕ} (hi : 1 ≤ i) (g v : E) (hv : ‖v‖ = 1) :
    d^2 * (∫ x, slope 𝕜 i g v x ∂μ)^4 ≤ ∫ x, height 𝕜 x g ^ (4*i-2) ∂μ := by
  have hm (y : E) : Continuous (fun x => ip x y) := continuous_id.inner continuous_const
  have hu : Continuous (fun x => ‖ip x g‖^(2*i-1)) := (hm g).norm.pow _
  have ht : Continuous (slope 𝕜 i g v) := ((hm g).norm.pow _).mul
    (RCLike.continuous_re.comp ((hm g).star.mul (hm v)))
  have h := directional hd (sphere_integrable (𝕜 := 𝕜) hs ht)
    (sphere_integrable (𝕜 := 𝕜) hs (hu.pow 2)) (sphere_integrable (𝕜 := 𝕜) hs (hu.pow 4))
    (sphere_integrable (𝕜 := 𝕜) hs ((hm v).norm.pow 2)) (hiso v hv)
    (Filter.Eventually.of_forall (slope_bound (𝕜 := 𝕜) hi g v))
  simpa only [height,← pow_mul,show (2*i-1)*4 = 2*(4*i-2) by omega] using h

end ProjectiveMomentLifting.PlaneMoments
