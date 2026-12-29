import ProjectiveMomentLifting.PlaneGeodesicFrame
import ProjectiveMomentLifting.PlaneGeodesicCenter
import ProjectiveMomentLifting.PlaneMomentsSegment

/-!
Averaging the fourth power of a difference over the unitary group
removes the choice of a meridian. Along each fixed arc the moving frame
has the same law at every time by right invariance.
-/

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "G" => unitary (E →L[𝕜] E)

open OrbitLaw

set_option maxHeartbeats 800000 in
theorem haar_segment (p : Plan)
    {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫_𝕜 = 0)
    {μ : Measure E} [IsProbabilityMeasure μ] (hs : ∀ᵐ r ∂μ, ‖r‖ = 1) (i : ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hu : θ ≤ Real.pi/2) :
    (∫ u : G, (wave 𝕜 p μ i 0 (u.val x) -
      wave 𝕜 p μ i 0 (u.val (point 𝕜 x w θ)))^4 ∂uniform G) ≤
      (Real.pi/2 * (2*i) / mass p i 0)^4 *
        (∫ u : G, velocity 𝕜 μ i (u.val x, u.val w)^4 ∂uniform G) := by
  letI := FiniteDimensional.proper 𝕜 E
  letI := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  let A := (Real.pi/2 * (2*i) / mass p i 0)^4
  let P := fun t : ℝ => point 𝕜 x w (t*θ)
  let V := fun t : ℝ => speed 𝕜 x w (t*θ)
  let F := fun (u : G) (t : ℝ) => velocity 𝕜 μ i (u.val (P t),u.val (V t))^4
  have hp : Continuous P := by unfold P point; fun_prop
  have hv : Continuous V := by unfold V speed; fun_prop
  have hc : Continuous (Function.uncurry F) := by
    have h : Continuous (fun q : G × ℝ => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((velocity_cont 𝕜 hs i).comp ((h.clm_apply (hp.comp continuous_snd)).prodMk
      (h.clm_apply (hv.comp continuous_snd)))).pow 4
  have hi : Integrable (Function.uncurry F) ((uniform G).prod angleLaw) := by
    obtain ⟨B,hB⟩ := (isCompact_univ.prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
    apply (integrable_const B).mono' hc.measurable.aestronglyMeasurable
    have ht : ∀ᵐ t ∂angleLaw, t ∈ Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ht] with z hz
    exact hB z ⟨Set.mem_univ _,Set.Ioc_subset_Icc_self hz⟩
  have he (t : ℝ) : (∫ u : G, F u t ∂uniform G) =
      ∫ u : G, velocity 𝕜 μ i (u.val x, u.val w)^4 ∂uniform G := by
    obtain ⟨h₁,h₂,h₃⟩ := arc_frame hx hw ho (t*θ)
    obtain ⟨v,e₁,e₂⟩ := frame_transport hx hw ho h₁ h₂ h₃
    rw [← integral_mul_right_eq_self (μ := uniform G)
      (fun u : G => velocity 𝕜 μ i (u.val x, u.val w)^4) v]
    apply integral_congr_ae
    filter_upwards with u
    change _ = velocity 𝕜 μ i (u.val (v.val x),u.val (v.val w))^4
    rw [e₁,e₂]
  let f := wave 𝕜 p μ i 0
  let y := point 𝕜 x w θ
  let D := fun u : G => (f (u.val x) - f (u.val y))^4
  have hD : Integrable D (uniform G) := by
    have hf : Measurable f := wave_meas p μ i 0
    have hB := wave_bound (𝕜 := 𝕜) p hs i 0
    apply bounded_integral (((hf.comp (eval_cont x).measurable).sub
      (hf.comp (eval_cont y).measurable)).pow_const 4)
      (C := ((1 / mass p i 0 + 1) + (1 / mass p i 0 + 1))^4)
    intro u
    simp only [Function.comp_apply]
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_sub _ _).trans
    exact add_le_add (hB _ ((unitary.norm_map _ _).trans hx))
      (hB _ ((unitary.norm_map _ _).trans (arc_frame hx hw ho θ).1))
  have hstep (u : G) : D u ≤ A * ∫ t, F u t ∂angleLaw := by
    have h := segment (𝕜 := 𝕜) p hs i (u.val x) (u.val w) hθ hu
    simpa only [D,f,y,F,P,V,A,point,speed,map_add,map_sub,map_smul] using h
  have hi' : Integrable (fun u => ∫ t, F u t ∂angleLaw) (uniform G) := hi.integral_prod_left
  apply le_trans (integral_mono hD (hi'.const_mul A) hstep)
  rw [integral_const_mul,integral_integral_swap hi]
  simp_rw [he]
  simp [A]

theorem geodesic_fourth (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫_𝕜 = 0)
    {μ : Measure E} [IsProbabilityMeasure μ] (hs : ∀ᵐ r ∂μ, ‖r‖ = 1) (i : ℕ) :
    (∫ y, wave 𝕜 p μ i 0 y ^ 4 ∂sphere 𝕜 x) ≤
    (Real.pi/2 * (2*i) / mass p i 0)^4 *
    (∫ u : G, velocity 𝕜 μ i (u.val x, u.val w) ^ 4 ∂uniform G) := by
  have hp : Phase (wave 𝕜 p μ i 0) 𝕜 := by
    intro c hc y
    simp only [wave,height,inner_smul_right,norm_mul,hc,one_mul]
  apply centered_fourth hx (wave_meas p μ i 0) (wave_bound p hs i 0)
    (wave_center p b hn hx hw ho hs i)
  intro z hz
  obtain ⟨θ,hθ,hu,he⟩ := latitude_fourth hx hw ho hp hz
  rw [he]
  exact haar_segment p hx hw ho hs i hθ hu

end ProjectiveMomentLifting.PlaneMoments
