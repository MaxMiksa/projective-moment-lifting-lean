import ProjectiveMomentLifting.RealTestMoment
import ProjectiveMomentLifting.PolarCoordinates
noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound
open Haar
set_option maxHeartbeats 1200000

theorem shiftAngle {f : ℝ → ℝ} (hc : Continuous f)
    (hp : ∀ t, f (t+π) = f t) (b : ℝ) :
    (∫ t in (0:ℝ)..π, f (t+b)) = ∫ t in (0:ℝ)..π, f t := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm π b]
  have e := intervalIntegral.integral_comp_add_right (a := 0) (b := b) f π
  simp only [hp,zero_add] at e
  linarith [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 b)
    (hc.intervalIntegrable (μ := volume) b (b+π)),intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 π) (hc.intervalIntegrable (μ := volume) π (b+π))]

theorem swapAngle {a : Space} (ha : ‖a‖ = 1) (f : ℝ → Space → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    (∫ t in (0:ℝ)..π, ∫ y, f t y ∂sphere ℝ a) =
    ∫ y, (∫ t in (0:ℝ)..π, f t y) ∂sphere ℝ a := by
  simp only [intervalIntegral.integral_of_le pi_pos.le]
  apply integral_integral_swap
  have e : (sphere ℝ a).restrict (Metric.sphere (0:Space) 1) = sphere ℝ a :=
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [Haar.support (𝕜 := ℝ) ha] with y hy
      simpa using hy)
  rw [← e, Measure.prod_restrict]
  apply IntegrableOn.mono_set (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_sphere (0:Space) 1)))
  exact Set.prod_mono Ioc_subset_Icc_self (Set.Subset.refl _)

def cylValue (F : ℝ × ℝ → ℝ) (t : ℝ) (y : Space) :=
  F ((1-y 2^2)*cos t^2,y 2^2)^2

theorem angleLayer {a : Space} (ha : ‖a‖ = 1) {F : ℝ × ℝ → ℝ}
    (h : Continuous F) (t : ℝ) :
    layer ((fun p => transverse F p ^ 2) ∘ Spherical.point) t =
      ∫ y, cylValue F t y ∂sphere ℝ a := by
  let x := point 0 0 1
  let w := point 0 1 0
  have hx : ‖x‖ = 1 := by simp [unit_point,x,point]
  have hw : ‖w‖ = 1 := by simp [unit_point,w,point]
  have ho : @inner ℝ Space _ x w = 0 := by simp [← dot_inner,dot,Fin.sum_univ_succ,unpack,x,w,point]
  let b (r : ℝ) := F ((1-r)*cos t^2,r)^2
  have e := halfDisintegrate ha hx hw ho (f := fun _ => 1) continuous_const
    (fun _ _ _ => rfl) (b := b) (by unfold b; fun_prop)
  refine Eq.trans ?_ (e.trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro r hr
    simp [transverse,Spherical.point,b,Haar.profile,Haar.average,mul_pow,
      Real.sq_sqrt (by nlinarith [hr.1,hr.2] : 0 ≤ 1-r^2)]
  · apply integral_congr_ae
    filter_upwards with y
    simp [cylValue,b,height,← dot_inner,dot,Fin.sum_univ_succ,unpack,x,point]

theorem angleSpin (F : ℝ × ℝ → ℝ) (h : Continuous F) (y : Space) (hy : ‖y‖ = 1) :
    (∫ t in (0:ℝ)..π, cylValue F t y) =
    ∫ t in (0:ℝ)..π, evalTest F ((spin t).val y)^2 := by
  have he := (unit_point y).mp hy
  have h0 : 0 ≤ 1-y 2^2 := by nlinarith [sq_nonneg (y 0),sq_nonneg (y 1)]
  obtain ⟨b,_,hb,hb'⟩ := angleRep (y 0) (y 1) (√(1-y 2^2)) (sqrt_nonneg _)
    (by rw [sq_sqrt h0];linarith)
  rw [← shiftAngle (f := fun t => cylValue F t y) (by unfold cylValue;fun_prop)
    (by intro t; simp [cylValue,cos_add_pi]) b]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [spin_apply]
  change F ((1-y 2^2)*cos (t+b)^2,y 2^2)^2 =
    F ((cos t*y 1-sin t*y 0)^2,y 2^2)^2
  rw [hb,hb',cos_add,show cos t * (√(1-y 2^2) * cos b) - sin t * (√(1-y 2^2) * sin b)
    = √(1-y 2^2)*(cos t*cos b - sin t*sin b) by ring,mul_pow,sq_sqrt h0]

theorem chartSphere (a : Space) (ha : ‖a‖ = 1) (F : ℝ × ℝ → ℝ) (h : Continuous F) :
    avg (fun p => transverse F (chart p)^2) = ∫ y, evalTest F y ^ 2 ∂Haar.sphere ℝ a := by
  let f (t : ℝ) (y : Space) := evalTest F ((spin t).val y)^2
  have hq (i : Fin 3) : Continuous (fun p : ℝ × Space => p.2 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hc : Continuous (Function.uncurry (cylValue F)) := by
    unfold Function.uncurry cylValue
    fun_prop
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × Space =>
      F ((cos p.1*p.2 1 - sin p.1*p.2 0)^2,p.2 2^2)^2)
    fun_prop
  have he (t) : (∫ y, f t y ∂sphere ℝ a) = ∫ y, evalTest F y ^ 2 ∂sphere ℝ a :=
    sphereTurn a (spin t) ((eval_continuous h).pow 2)
  refine (Spherical.law (f := fun p => transverse F p^2) (by unfold transverse;fun_prop)).trans ?_
  simp only [Spherical.spherical, angleLayer ha h]
  rw [swapAngle ha _ hc]
  have e : (∫ y, (∫ t in (0:ℝ)..π, cylValue F t y) ∂sphere ℝ a) =
      ∫ y, (∫ t in (0:ℝ)..π, f t y) ∂sphere ℝ a := by
    apply integral_congr_ae
    filter_upwards [Haar.support (𝕜 := ℝ) ha] with y hy
    exact angleSpin F h y hy
  rw [e, ← swapAngle ha _ hf]
  simp only [he,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [pi_ne_zero]

end ProjectiveMomentLifting.JointBound
