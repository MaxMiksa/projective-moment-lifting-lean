import ProjectiveMomentLifting.MovingPrice
import ProjectiveMomentLifting.LowSelection

/-! Exact linear selection prices over the full space of regular measures. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open ProjectiveModel Grouped
variable {E : Type*} [NormedAddCommGroup E]

section
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]

def complexPlan : Plan := ⟨3,1,by decide⟩

theorem complex_exact (b : OrthonormalBasis (Fin 3) ℂ E) (c : Chart ℂ E) :
    optimal (p := complexPlan) b c = 3 ∧ admissible (p := complexPlan) b c 3 := by
  have h := (ProjectiveModel.right_inverse (p := complexPlan) b c
    (by simpa [complexPlan,Plan.a] using Dirichlet.complex_shape)).1
  have he : 1+complexPlan.L = 3 := by
    norm_num [complexPlan,Plan.L,Plan.z,Plan.j,Plan.r]
  rw [he] at h
  have ha : admissible (p := complexPlan) b c 3 := ⟨by norm_num,h⟩
  obtain ⟨l,u⟩ := sandwich (p := complexPlan) b c ha
  exact ⟨le_antisymm u (by norm_num [threshold,complexPlan] at l; exact l),ha⟩

end

section
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]

def realPlan : Plan := ⟨4,2,by decide⟩

theorem real_exact (b : OrthonormalBasis (Fin 4) ℝ E) (c : Chart ℝ E) :
    optimal (p := realPlan) b c = 5/2 ∧ admissible (p := realPlan) b c (5/2) := by
  have h := (ProjectiveModel.right_inverse (p := realPlan) b c
    (by simpa [realPlan,Plan.a] using Dirichlet.real_shape)).1
  have he : 1+realPlan.L = 5/2 := by
    norm_num [realPlan,Plan.L,Plan.z,Plan.j,Plan.r]
  rw [he] at h
  have ha : admissible (p := realPlan) b c (5/2) := ⟨by norm_num,h⟩
  obtain ⟨l,u⟩ := sandwich (p := realPlan) b c ha
  exact ⟨le_antisymm u (by norm_num [threshold,realPlan] at l; exact l),ha⟩

end
end ProjectiveMomentLifting.Moving
