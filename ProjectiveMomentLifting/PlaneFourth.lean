import ProjectiveMomentLifting.PlaneGeodesic
import ProjectiveMomentLifting.PlaneOrthogonal
import ProjectiveMomentLifting.PlaneScale
import ProjectiveMomentLifting.HigherLiftInputs

/-! Fourth moment on the sphere by integration along great circles. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory HighOrder HigherLift Haar
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

theorem fourthWave (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ)) : Fourth 𝕜 E p := by
  intro μ hμ hs hiso x hx i hi hj
  have hd : 2 ≤ Module.finrank 𝕜 E := by
    rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin]
    nlinarith [p.order,p.threshold]
  obtain ⟨w,hw,ho⟩ := OrbitLaw.perpendicular hd hx
  have h₁ := geodesic_fourth p b hn hx hw ho hs i
  have h₂ := orthogonal_fourth p b hn hx hw ho hs hiso hi
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (p.d:ℝ))).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (scaleArc p hi hj)

end ProjectiveMomentLifting.PlaneMoments
