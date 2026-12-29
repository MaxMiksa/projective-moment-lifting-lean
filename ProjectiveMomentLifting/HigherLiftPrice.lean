import ProjectiveMomentLifting.HigherLiftFrames
import ProjectiveMomentLifting.AnchorDual

/-! Countably additive anchored lifts with the high-order estimate. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open Coordinates Measured Realized Anchor
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

def budget (p : Plan) :=
  2*p.L + 2/(p.d:ℝ) + p.L*((p.k:ℝ)+2*p.r)*128^p.j/(p.d:ℝ)^(5/4:ℝ)

theorem budget_eq : budget p = (upper p + 1)/p.d := by
  have hd : 0 < (p.d:ℝ) := by exact_mod_cast (show 0 < p.d by have := dim p; omega)
  rw [budget,upper,show (5/4:ℝ) = 1/4+1 by norm_num,Real.rpow_add hd,Real.rpow_one]
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] in
include b in
theorem target (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ)) (h : PlaneBound 𝕜 E p) :
    Ratio.Target 𝕜 E p.d (upper p) := by
  intro f η n v hm hp hs he hl hv
  rw [← tsum_fintype]
  exact GammaBounds.center (dim p) (by simpa using Module.finrank_eq_card_basis b.toBasis)
    b (bound p b hn h) f η v hm hp hs he (fun c => hl.1 ⟨c,rfl⟩) hv

theorem signed_lift (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ)) (h : PlaneBound 𝕜 E p)
    (u : G) (σ : Iso p.d (feature (p := grouped p) b)) :
    Anchor.budget (p := grouped p) b u σ (budget p) := by
  rw [budget_eq]
  have hL := p.bound.1
  have hc : 0 ≤ upper p := by unfold upper; positivity
  exact Anchor.budget_of_target (p := grouped p) b (target p b hn h) hc u σ

theorem price_bound (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ)) (h : PlaneBound 𝕜 E p)
    (u : G) : Anchor.cIso (p := grouped p) b u ≤ budget p :=
  (Anchor.optimal (p := grouped p) b u (signed_lift p b hn h u)).2.1

end ProjectiveMomentLifting.HigherLift
