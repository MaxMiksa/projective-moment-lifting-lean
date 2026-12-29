import ProjectiveMomentLifting.HigherBetaMixed
import ProjectiveMomentLifting.PlaneBudgetExpansion

/-! Centered mixed powers on the unit sphere, and their pairing with a test. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open HigherBeta PlaneMoments PlaneBudget
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

def mass (p : Plan) (k l : ℕ) :=
  ∫ t, monomial k l t ∂Beta.base p.d (1/(p.n:ℝ))

theorem mass_pos (k l : ℕ) : 0 < mass p k l := by
  have hα : 0 < 1/(p.n:ℝ) := by linarith [shape_lower p]
  have hd : 1 < (p.d:ℝ) := by exact_mod_cast (show 1 < p.d by have := dim p;omega)
  exact (mixed_tilt hα (mul_pos (sub_pos.mpr hd) hα) k l).1

variable (𝕜) in
def wave (μ : Measure E) (k l : ℕ) (y : E) :=
  (∫ x, monomial k l (height 𝕜 x y) ∂μ)/mass p k l - 1

omit [CompleteSpace E] in
theorem wave_meas (μ : Measure E) [IsProbabilityMeasure μ] (k l : ℕ) :
    Measurable (wave 𝕜 p μ k l) := by
  letI := FiniteDimensional.proper 𝕜 E
  have hm : Continuous (fun z : E × E => height 𝕜 z.2 z.1) :=
    (continuous_snd.inner continuous_fst).norm.pow 2
  exact ((StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f := fun y x => monomial k l (height 𝕜 x y))
    ((measurable_monomial k l).comp hm.measurable).stronglyMeasurable)).div_const _).sub measurable_const

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [BorelSpace E] in
theorem wave_bound (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) (k l : ℕ) (y : E) (hy : ‖y‖ = 1) :
    |wave 𝕜 p μ k l y| ≤ 1 / mass p k l + 1 := by
  unfold wave
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_div,abs_of_pos (mass_pos p k l)]
  exact add_le_add (div_le_div_of_nonneg_right
    (abs_mean (hs.mono fun x hx => bound_monomial k l (height_mem hx hy))) (mass_pos p k l).le) le_rfl

include b in
theorem wave_integral (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hf : Measurable f) (hp : Phase f 𝕜) (hc : ∀ y, |f y| ≤ C) (k l : ℕ) :
    (∫ y, f y * wave 𝕜 p μ k l y ∂sphere 𝕜 a) =
      shift p (1/(p.n:ℝ)) (test 𝕜 a w μ f) (∫ y, f y ∂sphere 𝕜 a) k l := by
  have hα : 0 < 1/(p.n:ℝ) := by linarith [shape_lower p]
  have hd : 1 < (p.d:ℝ) := by exact_mod_cast (show 1 < p.d by have := dim p;omega)
  have e := average_weight p b hn ha hw ho hs hf hp hc (measurable_monomial k l)
    (M := 1) (fun _ ht => bound_monomial _ _ ht)
  let v := fun y => ∫ x, monomial k l (height 𝕜 x y) ∂μ
  have hv : Measurable v := by
    letI := FiniteDimensional.proper 𝕜 E
    have hm : Continuous (fun z : E × E => height 𝕜 z.2 z.1) :=
      (continuous_snd.inner continuous_fst).norm.pow 2
    exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
      (f := fun y x => monomial k l (height 𝕜 x y))
      ((measurable_monomial k l).comp hm.measurable).stronglyMeasurable)
  have hi : Integrable (fun y => v y * f y) (sphere 𝕜 a) := by
    apply (integrable_const (1*C)).mono' (hv.mul hf).aestronglyMeasurable
    filter_upwards [Haar.support (𝕜 := 𝕜) ha] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    have hh : |v y| ≤ 1 := abs_mean (hs.mono fun x hx =>
      bound_monomial k l (height_mem (𝕜 := 𝕜) hx hy))
    exact mul_le_mul hh (hc _) (abs_nonneg _) zero_le_one
  rw [shift,(mixed_tilt hα (mul_pos (sub_pos.mpr hd) hα) k l).2]
  unfold Beta.base at e
  rw [e,← integral_div,← integral_sub (hi.div_const _) (bounded_integral hf hc)]
  apply integral_congr_ae
  filter_upwards with y
  change f y * (v y / mass p k l - 1) = v y * f y / mass p k l - f y
  ring

include b in
theorem diagonal (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hf : Measurable f) (hp : Phase f 𝕜) (hc : ∀ y, |f y| ≤ C)
    {x : E} (hx : ‖x‖ = 1) (k l : ℕ) :
    pairing 𝕜 x x f (wave 𝕜 p μ k l) =
      shift p (1/(p.n:ℝ)) (test 𝕜 a w μ f) (∫ y, f y ∂sphere 𝕜 a) k l := by
  rw [← wave_integral p b hn ha hw ho hs hf hp hc k l,
    ← Haar.independent (𝕜 := 𝕜) (ha.trans hx.symm),sphere,
    integral_map (eval_cont _).measurable.aemeasurable
      (hf.mul (wave_meas p μ k l)).aestronglyMeasurable]
  rfl

end ProjectiveMomentLifting.HigherLift
