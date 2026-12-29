import ProjectiveMomentLifting.HigherLiftFields
import ProjectiveMomentLifting.PlaneFourth

/-! High-order Parseval bounds over both scalar fields. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Simplex Filter Asymptotics Coordinates Measured
open scoped Topology

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem spherical (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (hn : GammaRatio.shape 𝕜 = 1/(n:ℝ)) :
    Spherical 𝕜 n := by
  intro p he
  letI := borel (plane 𝕜 p.d)
  letI : BorelSpace (plane 𝕜 p.d) := ⟨rfl⟩
  exact PlaneMoments.fourthWave p (Simplex.basis 𝕜 p.d) (by rw [he];exact hn)

theorem real_growth : Growth.Estimate ℝ 2 :=
  real_estimate (spherical ℝ Dirichlet.real_shape)

theorem complex_growth : Growth.Estimate ℂ 1 :=
  complex_estimate (spherical ℂ Dirichlet.complex_shape)

theorem real_gamma (p : Plan) (he : p.n = 2) :
    Extrema.gamma ℝ p.d ≤ (upper p : EReal) :=
  GammaBounds.fix_target (dim p) (real_growth p he)

theorem complex_gamma (p : Plan) (he : p.n = 1) :
    Extrema.gamma ℂ p.d ≤ (upper p : EReal) :=
  GammaBounds.fix_target (dim p) (complex_growth p he)

theorem real_rate :
    (fun d => Growth.coefficient ℝ d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ)/Real.log d) ∧
    Tendsto (fun d => Growth.coefficient ℝ d / (d:ℝ)) atTop (𝓝 2) :=
  real_parseval (spherical ℝ Dirichlet.real_shape)

theorem complex_rate :
    (fun d => Growth.coefficient ℂ d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ)/Real.log d) ∧
    Tendsto (fun d => Growth.coefficient ℂ d / (d:ℝ)) atTop (𝓝 2) :=
  complex_parseval (spherical ℂ Dirichlet.complex_shape)

section Anchors
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (p : Plan)

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin p.d) ℝ E)

include b in
theorem real_plane (he : p.n = 2) : PlaneBound ℝ E p := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact real_correlation p b he (PlaneMoments.fourthWave p b (by rw [he];exact Dirichlet.real_shape))

variable [MeasurableSpace E] [BorelSpace E]
theorem real_anchor (he : p.n = 2) (u : unitary (E →L[ℝ] E)) :
    Anchor.cIso (p := grouped p) b u ≤ budget p ∧
    ∀ σ : Iso p.d (feature (p := grouped p) b),
      Anchor.budget (p := grouped p) b u σ (budget p) := by
  have hn : GammaRatio.shape ℝ = 1/(p.n:ℝ) := by rw [he];exact Dirichlet.real_shape
  exact ⟨price_bound p b hn (real_plane p b he) u, signed_lift p b hn (real_plane p b he) u⟩
end Real

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis (Fin p.d) ℂ E)

include b in
theorem complex_plane (he : p.n = 1) : PlaneBound ℂ E p := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact complex_correlation p b he
    (PlaneMoments.fourthWave p b (by rw [he];exact Dirichlet.complex_shape))

variable [MeasurableSpace E] [BorelSpace E]
theorem complex_anchor (he : p.n = 1) (u : unitary (E →L[ℂ] E)) :
    Anchor.cIso (p := grouped p) b u ≤ budget p ∧
    ∀ σ : Iso p.d (feature (p := grouped p) b),
      Anchor.budget (p := grouped p) b u σ (budget p) := by
  have hn : GammaRatio.shape ℂ = 1/(p.n:ℝ) := by rw [he];exact Dirichlet.complex_shape
  exact ⟨price_bound p b hn (complex_plane p b he) u, signed_lift p b hn (complex_plane p b he) u⟩
end Complex
end Anchors
end ProjectiveMomentLifting.HigherLift
