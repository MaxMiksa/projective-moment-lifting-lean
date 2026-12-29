import ProjectiveMomentLifting.SignalCuts

noncomputable section
namespace ProjectiveMomentLifting.Signal
open MeasureTheory Set
set_option maxHeartbeats 1200000

/-! Truncated mass and first moment of the real three dimensional law. -/

def realLaw := Beta.base 3 (1/2)
theorem real_eq : realLaw = Beta.law (1/2) 1 := by norm_num [realLaw,Beta.base]

instance : IsProbabilityMeasure realLaw := by
  rw [real_eq]
  exact Beta.probability (by norm_num) zero_lt_one

theorem real_support : Supported realLaw := by
  rw [real_eq]
  exact Beta.support _ _

theorem real_mean : (∫ t, t ∂realLaw) = 1/3 :=
  Beta.mean_T (by norm_num) (by norm_num)

theorem real_mass {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioo (0:ℝ) x, Beta.weight (1/2) 1 t) = 2*Real.sqrt x := by
  have e : Beta.weight (1/2) 1 = fun t => t ^ (-(1/2):ℝ) := by
    funext t
    rw [Beta.weight, show (1/2:ℝ)-1 = -(1/2) by ring, sub_self, Real.rpow_zero, mul_one]
  rw [e,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),
    show -(1/2:ℝ)+1 = 1/2 by ring, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),
    Real.sqrt_eq_rpow]
  ring

theorem real_z : Beta.Z (1/2) 1 = 2 := by
  unfold Beta.Z
  simpa using real_mass zero_le_one

theorem real_F {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : F realLaw x = Real.sqrt x := by
  rw [real_eq,F_eq (by norm_num) zero_lt_one hu,real_z,real_mass hx]
  ring

theorem real_G {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    G realLaw x = x*Real.sqrt x/3 := by
  have e : ∀ t ∈ Ioo (0:ℝ) x, Beta.weight (1/2) 1 t*t = t ^ (1/2:ℝ) := by
    intro t ht
    rw [Beta.weight, sub_self, Real.rpow_zero, mul_one,← Real.rpow_add_one ht.1.ne',
      sub_add_cancel]
  unfold G
  rw [real_eq,trunc (by norm_num) zero_lt_one hu (fun t => t),real_z,
    setIntegral_congr_fun measurableSet_Ioo e,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx, integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2)),
    Real.zero_rpow (by norm_num : (1/2:ℝ)+1 ≠ 0),Real.sqrt_eq_rpow]
  rcases hx.eq_or_lt with rfl|h
  · norm_num [Real.zero_rpow]
  rw [Real.rpow_add_one h.ne']
  ring

end ProjectiveMomentLifting.Signal
