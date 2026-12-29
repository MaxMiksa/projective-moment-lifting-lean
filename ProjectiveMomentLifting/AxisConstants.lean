import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import ProjectiveMomentLifting.Budget
open scoped InnerProductSpace ComplexConjugate
open Module Submodule
namespace ProjectiveMomentLifting.Axis
noncomputable section

def Transition (b c : ℝ) : Prop :=
  2 < c ∧ Budget.cross ^ 2 ≤ (c - 2) * (c - 2 - b)

theorem cross_bound : Budget.cross ^ 2 ≤ 195 / 4 := by
  unfold Budget.cross
  have hs : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem first : Transition 1 (19 / 2) :=
  ⟨by norm_num,cross_bound.trans (by norm_num)⟩

theorem second : Transition (19 / 2) (61 / 4) :=
  ⟨by norm_num,cross_bound.trans (by norm_num)⟩

theorem third : Transition (61 / 4) 20 :=
  ⟨by norm_num,cross_bound.trans (by norm_num)⟩

theorem Transition.bound {b c : ℝ} (h : Transition b c) (s t : ℝ) :
    2 * (s ^ 2 + t ^ 2) + 2 * Budget.cross * (s * t) + b * t ^ 2 ≤
      c * (s ^ 2 + t ^ 2) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.1)
  linarith only [sq_nonneg ((c - 2) * s - Budget.cross * t),
    mul_le_mul_of_nonneg_right h.2 (sq_nonneg t)]

theorem Transition.estimate {b c : ℝ} (h : Transition b c)
    {s t d u v w z : ℝ} (hd : 0 ≤ d)
    (hu : |u| ≤ d * (s ^ 2 + t ^ 2)) (hv : |v| ≤ d)
    (hw : |w| ≤ d * t ^ 2) (hz : |z| ≤ Budget.cross * d * (s * t)) :
    |u - s ^ 2 * v - w + 2 * z| + b * d * t ^ 2 ≤ c * d * (s ^ 2 + t ^ 2) := by
  have hv' := mul_le_mul_of_nonneg_left hv (sq_nonneg s)
  rw [← abs_of_nonneg (sq_nonneg s)] at hv'
  rw [← abs_mul, abs_of_nonneg (sq_nonneg s)] at hv'
  have hh := mul_le_mul_of_nonneg_left (h.bound s t) hd
  rw [abs_le] at hu hv' hw hz
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith only [hu,hv',hw,hz,hh]

end
end ProjectiveMomentLifting.Axis
