import ProjectiveMomentLifting.PlaneOrthogonalSlope
import ProjectiveMomentLifting.PlaneMomentsSegmentCore

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {x w : E} {μ : Measure E} [IsProbabilityMeasure μ]


omit [MeasurableSpace E] [BorelSpace E] in
/-- Inserting a random unitary fixing the first column does not change
the Haar law. The joint integrability statement permits averaging any
pointwise conditional bound afterwards. -/
theorem fix_first (x w : E) {F : E × E → ℝ} (hf : Continuous F) :
    Integrable (fun u : G => ∫ v : fixer 𝕜 x, F (u.val x,u.val ((v⁻¹).val.val w))
      ∂uniform (fixer 𝕜 x)) (uniform G) ∧
    (∫ u : G, F (u.val x,u.val w) ∂uniform G) =
      ∫ u : G, ∫ v : fixer 𝕜 x, F (u.val x,u.val ((v⁻¹).val.val w))
        ∂uniform (fixer 𝕜 x) ∂uniform G := by
  letI := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  let f := fun u : G => F (u.val x,u.val w)
  have hc : Continuous f := hf.comp ((eval_cont x).prodMk (eval_cont w))
  have hv : Continuous (fun q : G × fixer 𝕜 x => q.1*q.2.val⁻¹) :=
    continuous_fst.mul (continuous_subtype_val.comp continuous_snd).inv
  have hi : Integrable (Function.uncurry (fun (u : G) (v : fixer 𝕜 x) => f (u*v.val⁻¹)))
      ((uniform G).prod (uniform (fixer 𝕜 x))) :=
    compact_mean_integrable (hc.comp hv)
  have he (u : G) (v : fixer 𝕜 x) : f (u*v.val⁻¹) =
      F (u.val x,u.val ((v⁻¹).val.val w)) := by
    change F (u.val ((v⁻¹).val.val x),u.val ((v⁻¹).val.val w)) = _
    rw [show (v⁻¹).val.val x = x from (v⁻¹).property]
  simp_rw [← he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_right_eq_self f]
  simp [f]

theorem integrated_height (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    (hs : ∀ᵐ r ∂μ, ‖r‖ = 1) (n : ℕ) :
    Integrable (fun u : G => ∫ r, height 𝕜 r (u.val x)^n ∂μ) (uniform G) ∧
    (∫ u : G, ∫ r, height 𝕜 r (u.val x)^n ∂μ ∂uniform G) = mass p n 0 := by
  letI := FiniteDimensional.proper 𝕜 E
  letI := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  let f := fun (u : G) r => height 𝕜 r (u.val x)^n
  have hc : Continuous (Function.uncurry f) :=
    ((continuous_snd.inner ((eval_cont x).comp continuous_fst)).norm.pow 2).pow _
  have hi : Integrable (Function.uncurry f) ((uniform G).prod μ) := by
    apply (integrable_const (1:ℝ)).mono' hc.measurable.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with z hz
    have ht := height_mem (𝕜 := 𝕜) (show ‖z.2‖ = 1 from hz)
      ((unitary.norm_map z.1 x).trans hx)
    change ‖height 𝕜 z.2 (z.1.val x)^n‖ ≤ 1
    rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact pow_le_one₀ ht.1 ht.2
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  refine Eq.trans (b := ∫ _ : E, mass p n 0 ∂μ) (integral_congr_ae ?_) (by simp)
  filter_upwards [hs] with r hr
  have h : (∫ y, height 𝕜 r y ^ n ∂sphere 𝕜 x) = mass p n 0 := by
    simpa [HigherBeta.monomial] using sphere_monomial p b hn hx hw ho hr n 0
  rw [sphere,integral_map (eval_cont _).measurable.aemeasurable
    ((height_cont _).pow n).measurable.aestronglyMeasurable] at h
  exact h

theorem orthogonal_fourth (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    (hs : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (hiso : ∀ y : E, ‖y‖ = 1 → (p.d:ℝ)*(∫ r, height 𝕜 r y ∂μ) = 1)
    {i : ℕ} (hi : 2 ≤ i) :
    (p.d:ℝ)^2 * (∫ u : G, velocity 𝕜 μ i (u.val x, u.val w) ^ 4 ∂uniform G) ≤
    (mass p 2 0 / mass p 0 2) * mass p (4*i-2) 0 := by
  obtain ⟨hi₁,he₁⟩ := fix_first (𝕜 := 𝕜) x w ((velocity_cont 𝕜 hs i).pow 4)
  obtain ⟨hi₂,he₂⟩ := integrated_height p b hn hx hw ho hs (4*i-2)
  rw [he₁,← he₂,← integral_const_mul,← integral_const_mul]
  apply integral_mono (hi₁.const_mul _) (hi₂.const_mul _)
  exact conditional_fourth p b hn hx hw ho hs hiso (by omega : 1 ≤ i)

end ProjectiveMomentLifting.PlaneMoments
