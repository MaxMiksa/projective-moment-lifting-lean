import ProjectiveMomentLifting.HigherLiftCombine
import ProjectiveMomentLifting.HigherLiftComplex
import ProjectiveMomentLifting.HigherLiftReal
import ProjectiveMomentLifting.HigherLiftPrice

/-! Angular identities for both fields and the high-order comparison. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Simplex
universe v
variable {E : Type v} [NormedAddCommGroup E]

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]

theorem real_angle (p : Plan) (b : OrthonormalBasis (Fin p.d) ℝ E) (he : p.n = 2) :
    HalfAngle ℝ E p :=
  half_angle p b (by rw [he];exact Dirichlet.real_shape) (real_circular p he)

theorem real_correlation (p : Plan) (b : OrthonormalBasis (Fin p.d) ℝ E) (he : p.n = 2)
    (h : Fourth ℝ E p) : Correlation ℝ E p :=
  correlation p b (by rw [he];exact Dirichlet.real_shape) h (real_angle p b he)
end Real

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]

theorem complex_angle (p : Plan) (b : OrthonormalBasis (Fin p.d) ℂ E) (he : p.n = 1) :
    HalfAngle ℂ E p :=
  half_angle p b (by rw [he];exact Dirichlet.complex_shape) (complex_circular p he)

theorem complex_correlation (p : Plan) (b : OrthonormalBasis (Fin p.d) ℂ E) (he : p.n = 1)
    (h : Fourth ℂ E p) : Correlation ℂ E p :=
  correlation p b (by rw [he];exact Dirichlet.complex_shape) h (complex_angle p b he)
end Complex

/-- The only spherical moment used for the two fixed-target suprema. -/
def Spherical (𝕜 : Type) [RCLike 𝕜] (n : ℕ) :=
  ∀ (p : Plan), p.n = n →
    letI := borel (plane 𝕜 p.d)
    letI : BorelSpace (plane 𝕜 p.d) := ⟨rfl⟩
    Fourth 𝕜 (plane 𝕜 p.d) p

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
theorem real_estimate (h : Spherical ℝ 2) : Growth.Estimate ℝ 2 := by
  apply growth Dirichlet.real_shape
  intro p he
  letI := borel (plane ℝ p.d)
  letI : BorelSpace (plane ℝ p.d) := ⟨rfl⟩
  exact real_correlation p (Simplex.basis ℝ p.d) he (h p he)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
theorem complex_estimate (h : Spherical ℂ 1) : Growth.Estimate ℂ 1 := by
  apply growth Dirichlet.complex_shape
  intro p he
  letI := borel (plane ℂ p.d)
  letI : BorelSpace (plane ℂ p.d) := ⟨rfl⟩
  exact complex_correlation p (Simplex.basis ℂ p.d) he (h p he)

open Filter Asymptotics
open scoped Topology
theorem real_parseval (h : Spherical ℝ 2) :
    (fun d => Growth.coefficient ℝ d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ)/Real.log d) ∧
    Tendsto (fun d => Growth.coefficient ℝ d / (d:ℝ)) atTop (𝓝 2) :=
  Growth.asymptotic ℝ (Or.inr rfl) Dirichlet.real_shape (real_estimate h)

theorem complex_parseval (h : Spherical ℂ 1) :
    (fun d => Growth.coefficient ℂ d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ)/Real.log d) ∧
    Tendsto (fun d => Growth.coefficient ℂ d / (d:ℝ)) atTop (𝓝 2) :=
  Growth.asymptotic ℂ (Or.inl rfl) Dirichlet.complex_shape (complex_estimate h)

end ProjectiveMomentLifting.HigherLift
