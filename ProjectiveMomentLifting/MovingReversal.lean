import ProjectiveMomentLifting.MovingExact
import ProjectiveMomentLifting.MovingEstimate
import ProjectiveMomentLifting.MovingNumbers

/-! Reversal of the field comparison for linear right inverses.
The infima are over all bounded linear selections of regular measures. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open ProjectiveModel Grouped
variable {E : Type*} [NormedAddCommGroup E]

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 180000

section
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]

theorem real_strict (b : OrthonormalBasis (Fin 3) ℝ E) (c : Chart ℝ E) :
    3.048 < optimal (p := LowSelection.index) b c :=
  strict (p := LowSelection.index) b c 2 (Or.inr rfl)
    (by simpa using Dirichlet.real_shape) _
    ⟨4,by norm_num,LowSelection.right_inverse b c⟩ real_numbers

end

section
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]

def fourPlan : Plan := ⟨4,1,by decide⟩

theorem complex_strict (b : OrthonormalBasis (Fin 4) ℂ E) (c : Chart ℂ E) :
    2.548 < optimal (p := fourPlan) b c :=
  strict (p := fourPlan) b c 1 (Or.inl rfl)
    (by simpa using Dirichlet.complex_shape) _
    ⟨4,by norm_num,(ProjectiveModel.right_inverse (p := fourPlan) b c
      (by simpa [fourPlan,Plan.a] using Dirichlet.complex_shape)).2⟩ (by simpa [fourPlan] using complex_numbers)

end

end ProjectiveMomentLifting.Moving
