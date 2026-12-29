import ProjectiveMomentLifting.OrbitLimit
import ProjectiveMomentLifting.CyclicRotate

/-! The high frequency correction uses only the constant component
of the discrete transform. No inverse of that transform is assumed. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000

theorem real_three_bound : Finite.Cquot ℝ 3 ≤ 3 + Real.sqrt (38885/1000000) :=
  rotation_bound (B := rotations)
    ⟨rotations_orthonormal,rotations_third,rotations_transfer⟩ polynomials all_degrees

theorem real_three : Finite.Cquot ℝ 3 < 3.1972 := by
  apply real_three_bound.trans_lt
  have h : Real.sqrt (38885/1000000) < 0.1972 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  linarith

end ProjectiveMomentLifting.Cyclic
