import ProjectiveMomentLifting.TripleTarget
import ProjectiveMomentLifting.TetraTest

/-! Three-dimensional bounds for the fixed-target Parseval supremum. -/

namespace ProjectiveMomentLifting.Triple

set_option maxHeartbeats 1500000

theorem real_gamma : Extrema.gamma ℝ 3 ≤ ((583/47 : ℝ) : EReal) := by
  apply (UniformFrame.real (by decide : 3 ≤ 3) (by norm_num : (0:ℝ) ≤ 583/47)).mp
  rw [show (583/47:ℝ) = 13-4/(47/7) by norm_num]
  exact target (Simplex.basis ℝ 3) (realUpper (Simplex.basis ℝ 3))

theorem complex_gamma : Extrema.gamma ℂ 3 ≤ ((37/3 : ℝ) : EReal) := by
  apply (UniformFrame.complex (by decide : 3 ≤ 3) (by norm_num : (0:ℝ) ≤ 37/3)).mp
  rw [show (37/3:ℝ) = 13-4/6 by norm_num]
  exact target (Simplex.basis ℂ 3) (complexUpper (Simplex.basis ℂ 3))

theorem gamma_bounds :
    Extrema.gamma ℝ 3 ∈ Set.Icc ((7:ℝ) : EReal) ((583/47 : ℝ) : EReal) ∧
    Extrema.gamma ℂ 3 ∈ Set.Icc ((7:ℝ) : EReal) ((37/3 : ℝ) : EReal) :=
  ⟨⟨TetraTest.real_lower,real_gamma⟩,⟨TetraTest.complex_lower,complex_gamma⟩⟩

end ProjectiveMomentLifting.Triple
