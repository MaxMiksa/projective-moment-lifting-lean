import ProjectiveMomentLifting.Identification
import ProjectiveMomentLifting.ProjectiveCost

/-! The anchor formula with the total variation defined by all bounded
Borel functions on ordered frames. -/
noncomputable section
namespace ProjectiveMomentLifting.ProjectiveCost
open MeasureTheory Grouped Measured Coordinates Realized Anchor Simplex
open scoped Haar
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)

def tvIso : ℝ :=
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  ⨆ a : Iso p.d (feature b), (Prices.transport (frame b) (law b a)
    (law b (base (columns b) 1))).toReal

theorem agrees {G : ℝ} (hg : 0 ≤ G) (ht : Ratio.Target 𝕜 E p.d G) :
    tvIso b = iso b := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := FiniteDimensional.proper 𝕜 E
  apply iSup_congr
  intro a
  have h := Prices.identification _ _ _ (frame_cont b) (budget_of_target b ht hg 1 a)
  exact (congrArg EReal.toReal h.2.2).trans (EReal.toReal_coe _)

variable {d : ℕ}

theorem exactTV (hd : 3 ≤ d) (c : OrthonormalBasis (Fin d) 𝕜 (plane 𝕜 d))
    (he : Extrema.gamma 𝕜 d = (((d:ℝ)*iso (p := index hd) c-1 : ℝ) : EReal)) :
    Extrema.gamma 𝕜 d = (((d:ℝ)*tvIso (p := index hd) c-1 : ℝ) : EReal) := by
  have h := EReal.coe_le_coe_iff.mp ((Extrema.gamma_lower 𝕜 hd).trans he.le)
  have h' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have ht := Ratio.target he.le
  rw [agrees (p := index hd) c (by linarith) ht]
  exact he

theorem real_anchor (hd : 3 ≤ d) (c : OrthonormalBasis (Fin d) ℝ (plane ℝ d)) :
    Extrema.gamma ℝ d = (((d:ℝ)*tvIso (p := index hd) c-1 : ℝ) : EReal) :=
  exactTV hd c (real hd c)

theorem complex_anchor (hd : 3 ≤ d) (c : OrthonormalBasis (Fin d) ℂ (plane ℂ d)) :
    Extrema.gamma ℂ d = (((d:ℝ)*tvIso (p := index hd) c-1 : ℝ) : EReal) :=
  exactTV hd c (complex hd c)

end ProjectiveMomentLifting.ProjectiveCost
