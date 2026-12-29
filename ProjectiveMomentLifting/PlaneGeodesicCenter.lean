import ProjectiveMomentLifting.PlaneMomentsRotation
import ProjectiveMomentLifting.HigherLiftStabilizer

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "G" => unitary (E →L[𝕜] E)

open OrbitLaw

theorem wave_center (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫_𝕜 = 0)
    {μ : Measure E} [IsProbabilityMeasure μ] (hs : ∀ᵐ r ∂μ, ‖r‖ = 1) (i : ℕ) :
    (∫ y, wave 𝕜 p μ i 0 y ∂sphere 𝕜 x) = 0 := by
  letI := FiniteDimensional.proper 𝕜 E
  let F := fun (y r : E) => height 𝕜 r y ^ i
  have hc : Continuous (Function.uncurry F) :=
    (((continuous_snd.inner continuous_fst).norm.pow 2).pow i)
  have hi : Integrable (Function.uncurry F) ((sphere 𝕜 x).prod μ) := by
    apply (integrable_const (1:ℝ)).mono' hc.measurable.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Haar.support (𝕜 := 𝕜) hx),
      Measure.quasiMeasurePreserving_snd.ae hs] with z hy hr
    have ht := height_mem (𝕜 := 𝕜) (show ‖z.2‖ = 1 from hr) (show ‖z.1‖ = 1 from hy)
    change ‖height 𝕜 z.2 z.1 ^ i‖ ≤ 1
    rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact pow_le_one₀ ht.1 ht.2
  have he : (∫ r, ∫ y, F y r ∂sphere 𝕜 x ∂μ) = mass p i 0 := by
    calc
      _ = ∫ _ : E, mass p i 0 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hs] with r hr
        simpa [F,HigherBeta.monomial] using sphere_monomial p b hn hx hw ho hr i 0
      _ = _ := by simp
  simp only [wave,HigherBeta.monomial,pow_zero,mul_one]
  change (∫ y, (∫ r, F y r ∂μ) / mass p i 0 - 1 ∂sphere 𝕜 x) = 0
  have hj : Integrable (fun y => ∫ r, F y r ∂μ) (sphere 𝕜 x) := hi.integral_prod_left
  rw [integral_sub (hj.div_const _) (integrable_const _),
    integral_div,integral_integral_swap hi,he,div_self (mass_pos p i 0).ne']
  simp

/-- The second endpoint is averaged before selecting a meridian. -/
theorem centered_fourth {x : E} (hx : ‖x‖ = 1)
    {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, ‖y‖ = 1 → |f y| ≤ B)
    (h0 : (∫ y, f y ∂sphere 𝕜 x) = 0)
    {C : ℝ} (hub : ∀ z, ‖z‖ = 1 →
      (∫ u : G, (f (u.val x) - f (u.val z))^4 ∂uniform G) ≤ C) :
    (∫ y, f y ^ 4 ∂sphere 𝕜 x) ≤ C := by
  letI := FiniteDimensional.proper 𝕜 E
  letI := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  let ν := sphere 𝕜 x
  let D := fun (u : G) z => f (u.val x) - f (u.val z)
  have hc : Continuous (fun q : G × E => q.1.val q.2) :=
    (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd
  have hm : Measurable (Function.uncurry D) :=
    (hf.comp ((eval_cont x).comp continuous_fst).measurable).sub (hf.comp hc.measurable)
  have hd (u : G) (z : E) (hz : ‖z‖ = 1) : |D u z| ≤ B+B :=
    (abs_sub _ _).trans (add_le_add (hb _ ((unitary.norm_map u x).trans hx))
      (hb _ ((unitary.norm_map u z).trans hz)))
  have hi : Integrable (Function.uncurry fun u z => D u z ^ 4) ((uniform G).prod ν) := by
    apply (integrable_const ((B+B)^4)).mono' (hm.pow_const 4).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Haar.support (𝕜 := 𝕜) hx)] with a ha
    change ‖D a.1 a.2 ^ 4‖ ≤ _
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd _ _ ha) _
  have hmean (u : G) : (∫ z, D u z ∂ν) = f (u.val x) := by
    have hi' : Integrable (fun z => f (u.val z)) ν := by
      apply (integrable_const B).mono' (hf.comp u.val.continuous.measurable).aestronglyMeasurable
      filter_upwards [Haar.support (𝕜 := 𝕜) hx] with z hz
      exact hb _ ((unitary.norm_map u z).trans hz)
    unfold D
    rw [integral_sub (integrable_const _) hi',
      ← integral_map u.val.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
    unfold ν
    rw [Haar.invariant,h0]
    simp
  have hi₁ : Integrable (fun u : G => f (u.val x)^4) (uniform G) := by
    apply bounded_integral ((hf.comp (eval_cont x).measurable).pow_const _) (C := B^4)
    intro u
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _ ((unitary.norm_map _ _).trans hx)) _
  rw [sphere,integral_map (eval_cont x).measurable.aemeasurable (hf.pow_const 4).aestronglyMeasurable]
  apply le_trans (integral_mono_ae hi₁ hi.integral_prod_left ?_)
  · change (∫ u : G, ∫ z, D u z ^ 4 ∂ν ∂uniform G) ≤ C
    rw [integral_integral_swap hi]
    simpa [Function.uncurry,ν] using integral_mono_ae hi.integral_prod_right (integrable_const C)
      ((Haar.support (𝕜 := 𝕜) hx).mono hub)
  · filter_upwards [hi.prod_right_ae] with u hu
    have hD : Integrable (D u) ν := by
      apply (integrable_const (B+B)).mono' ((hf.comp (eval_cont x).measurable |>.comp
        (measurable_const (a := u))).sub (hf.comp u.val.continuous.measurable)).aestronglyMeasurable
      exact (Haar.support (𝕜 := 𝕜) hx).mono (hd u)
    change f (u.val x)^4 ≤ _
    rw [← hmean u]
    exact fourth_average hD hu

end ProjectiveMomentLifting.PlaneMoments
