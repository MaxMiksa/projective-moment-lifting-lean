import ProjectiveMomentLifting.JointBound

noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound

set_option maxHeartbeats 800000

variable {F : ℝ → ℝ}

theorem squareSubstitution (h : Continuous F) :
    (∫ u in (0:ℝ)..1, F (u^2)*(2*u)) = ∫ t in (0:ℝ)..1, F t := by
  have e := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (f := fun x : ℝ => x^2) (f' := fun x => 2*x)
    (by intro x _; simpa using (hasDerivAt_id' x).pow 2)
    (by fun_prop) h
  simp only [zero_pow (by decide : 2 ≠ 0), one_pow, Function.comp_apply] at e
  exact e

theorem complementIntegral (h : Continuous F) :
    (∫ u in (0:ℝ)..1, 2*u^2*F (1-u^2)) =
      ∫ u in (0:ℝ)..1, 2*u*√(1-u^2)*F (u^2) := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => √(1-t)*F t) 1
  simp only [sub_self, sub_zero, sub_sub_cancel] at e
  rw [← squareSubstitution (by fun_prop : Continuous (fun t => √t*F (1-t))),
    ← squareSubstitution (by fun_prop : Continuous (fun t => √(1-t)*F t))] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simp only [Real.sqrt_sq hu.1]
    ring
  · apply intervalIntegral.integral_congr
    intro u _
    ring

private theorem integralBound {g w : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hw : Continuous w) (h : ∀ x ∈ Icc (0:ℝ) b, |g x| ≤ w x) :
    |∫ u in (0:ℝ)..b, g u| ≤ ∫ u in (0:ℝ)..b, w u := by
  rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
  apply norm_integral_le_of_norm_le (hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact h u (Ioc_subset_Icc_self hu)

private theorem weightMass :
    (∫ u in (0:ℝ)..1, 3/2*(1-u^2)) = 1 ∧
    (∫ u in (0:ℝ)..1, 3/2*u^2) = 1/2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_id'.pow 2).intervalIntegrable _ _)]
  norm_num [integral_pow]

theorem listIntegralBound (hc : Continuous F)
    (hf : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
      |F a + F b + F c| ≤ 1)
    (hq : (∫ u in (0:ℝ)..1, quadWeight u * F (u^2)) = 0) :
    ListData (F 1) := by
  refine ⟨fun u => F (u^2), by fun_prop, ?_, ?_, ?_, hq⟩
  · norm_num
    convert hf 1 0 0 zero_le_one le_rfl le_rfl (by norm_num) using 2
    ring
  · let P (t : ℝ) := ∫ v in (0:ℝ)..t, F v
    have hp (t : ℝ) : HasDerivAt P (F t) t :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have cp : Continuous P := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
    have parts : (∫ u in (0:ℝ)..1, P (1-u^2)) =
        ∫ u in (0:ℝ)..1, 2*u^2*F (1-u^2) := by
      have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (f := fun u => u * P (1-u^2))
        (f' := fun u => P (1-u^2) - 2*u^2*F (1-u^2)) (by
          intro u _
          convert (hasDerivAt_id' u).mul ((hp _).comp u
            (((hasDerivAt_id' u).pow 2).const_sub 1)) using 1
          simp [Function.comp_def]
          <;> ring) ((by fun_prop : Continuous (fun u => P (1-u^2) - 2*u^2*F (1-u^2))).intervalIntegrable _ _)
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun u => P (1-u^2))).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun u => 2*u^2*F (1-u^2))).intervalIntegrable _ _)] at d
      simpa [P, sub_eq_zero] using d
    have b := integralBound zero_le_one (by fun_prop : Continuous (fun u : ℝ => 3/2*(1-u^2)))
      (g := fun u => 3/2*(1-u^2)*F (u^2) + 3*P (1-u^2)) (by
        intro u hu
        let t := 1-u^2
        have ht : 0 ≤ t := by unfold t; nlinarith [hu.1, hu.2]
        have z := integralBound ht (continuous_const (y := (1:ℝ)))
          (g := fun v => F (u^2) + F v + F (t-v))
          (fun v hv => hf _ _ _ (sq_nonneg _) hv.1 (sub_nonneg.mpr hv.2) (by unfold t; ring))
        dsimp only at z
        rw [intervalIntegral.integral_add
          ((continuous_const.add hc).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun v => F (t-v))).intervalIntegrable _ _),
          intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
          intervalIntegral.integral_comp_sub_left, sub_self, sub_zero] at z
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at z
        change |3/2*t*F (u^2) + 3*P t| ≤ 3/2*t
        unfold P
        exact (show ∀ a b c : ℝ, |a*b+c+c| ≤ a → |3/2*a*b+3*c| ≤ 3/2*a
          from by intro a b c h; rw [abs_le] at *; constructor <;> linarith) t (F (u^2)) (P t) z)
    rw [weightMass.1, intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun u => 3/2*(1-u^2)*F (u^2))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u => 3*P (1-u^2))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, parts, complementIntegral hc,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun u => 3/2*(1-u^2)*F (u^2))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u => 3*(2*u*√(1-u^2)*F (u^2)))).intervalIntegrable _ _)] at b
    convert b using 2
    apply intervalIntegral.integral_congr
    intro u _
    unfold dirWeight
    ring
  · have b := integralBound zero_le_one (by fun_prop : Continuous (fun u : ℝ => 3/2*u^2))
      (g := fun u => 3/2*u^2*F 0 + (3/2*u^2*F (u^2) + 3/4*(2*u^2*F (1-u^2)))) (by
        intro u hu
        have z := hf 0 (u^2) (1-u^2) le_rfl (sq_nonneg _) (by nlinarith [hu.1,hu.2]) (by ring)
        rw [abs_le] at *
        constructor <;> nlinarith [mul_le_mul_of_nonneg_left z.1 (sq_nonneg u),
          mul_le_mul_of_nonneg_left z.2 (sq_nonneg u)])
    rw [weightMass.2, intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun u => 3/2*u^2*F 0)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u => 3/2*u^2*F (u^2) + 3/4*(2*u^2*F (1-u^2)))).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, weightMass.2,
      intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun u => 3/2*u^2*F (u^2))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u => 3/4*(2*u^2*F (1-u^2)))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, complementIntegral hc] at b
    have e : (∫ u in (0:ℝ)..1, edgeWeight u * F (u^2)) =
        2*((∫ u in (0:ℝ)..1, 3/2*u^2*F (u^2)) +
          3/4*(∫ u in (0:ℝ)..1, 2*u*√(1-u^2)*F (u^2))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun u => 3/2*u^2*F (u^2))).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun u => 3/4*(2*u*√(1-u^2)*F (u^2)))).intervalIntegrable _ _),
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      unfold edgeWeight
      ring
    dsimp only
    rw [zero_pow (by decide : 2 ≠ 0), e, abs_le]
    rw [abs_le] at b
    constructor <;> linarith

end ProjectiveMomentLifting.JointBound
