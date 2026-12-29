import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ProjectiveMomentLifting.Latitude
open MeasureTheory Set Real
open scoped Interval

def weight (s : ℝ) := (3/4:ℝ) * s ^ (1/2:ℝ) + (1/4:ℝ) * s ^ (-(1/2):ℝ)

theorem weight_mass : (∫ s in (0:ℝ)..1, weight s) = 1 := by
  unfold weight
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2)))]
  · norm_num [zero_rpow]
  · exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _

theorem tail_integral {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (∫ s in t..1, 2 * weight s / s) = 2 - 3 * √t + 1 / √t := by
  have hn : (0:ℝ) ∉ [[t,1]] := by rw [uIcc_of_le hu]; exact fun h => (not_le.mpr ht) h.1
  have h (s : ℝ) (hs : s ∈ [[t,1]]) :
      2 * weight s / s = (3/2:ℝ)*s^(-(1/2):ℝ) + (1/2:ℝ)*s^(-(3/2):ℝ) := by
    rw [uIcc_of_le hu] at hs
    have hpos := ht.trans_le hs.1
    unfold weight
    rw [show (-(3/2):ℝ) = -(1/2) - 1 by ring, rpow_sub hpos, rpow_one,
      rpow_neg hpos.le, ← sqrt_eq_rpow]
    have hp := sqrt_pos.mpr hpos
    field_simp
    linear_combination 96 * (√s)^2 * s * sq_sqrt hpos.le
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),
    integral_rpow (Or.inr ⟨(by norm_num : (-(3/2):ℝ) ≠ -1), hn⟩)]
  · rw [show (-(1/2):ℝ) + 1 = 1/2 by ring, show (-(3/2):ℝ) + 1 = -(1/2) by ring,
      one_rpow, one_rpow, rpow_neg ht.le, ← sqrt_eq_rpow]
    ring
  · exact (intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _

theorem exceptional_density {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    2 + weight t - (∫ s in t..1, 2 * weight s / s) = (15*t-3)/(4 * √t) := by
  rw [tail_integral ht hu]
  unfold weight
  rw [rpow_neg ht.le, ← sqrt_eq_rpow]
  have hp := sqrt_pos.mpr ht
  field_simp
  nlinarith [sq_sqrt ht.le]

end ProjectiveMomentLifting.Latitude
