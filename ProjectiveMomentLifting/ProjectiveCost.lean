import ProjectiveMomentLifting.AnchorUpper
import ProjectiveMomentLifting.TetraTest
import ProjectiveMomentLifting.RealAnchor

/-! Exact identification of the fixed-target supremum with the anchored
cost of lifting the difference of two projector distributions. -/
noncomputable section
namespace ProjectiveMomentLifting.ProjectiveCost
open MeasureTheory Grouped Measured Coordinates Realized Anchor Simplex
open scoped Haar

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)

/-- The frame used for the negative empirical marginal is the supplied basis. -/
def iso : ℝ :=
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  cIso b 1

theorem comparison (g : EReal) (ht : g ≠ ⊤) (hl : ((2*p.d-1:ℝ) : EReal) ≤ g)
    (h₁ : ∀ G : ℝ, g ≤ (G : EReal) → Ratio.Target 𝕜 E p.d G)
    (h₂ : ∀ G : ℝ, GammaBounds.Bound 𝕜 E p.d G → g ≤ (G : EReal)) :
    g = (((p.d:ℝ)*iso b-1 : ℝ) : EReal) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let G := g.toReal
  have eq : (G : EReal) = g :=
    EReal.coe_toReal ht (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hl)
  rw [← eq,EReal.coe_le_coe_iff] at hl
  have hr : (3:ℝ) ≤ p.d := by exact_mod_cast (show 3 ≤ p.d by have := p.valid;omega)
  have hg : 0 ≤ G := by linarith
  have tg := h₁ G eq.ge
  obtain ⟨_,hi,hb⟩ := optimal b 1 (budget_of_target b tg hg 1)
  have ht' := h₂ _ (homogeneous b 1 hb)
  rw [← eq,EReal.coe_le_coe_iff] at ht'
  change G ≤ max 1 ((p.d:ℝ)*iso b-1) at ht'
  change iso b ≤ (G+1)/p.d at hi
  rw [le_div_iff₀ (by linarith : (0:ℝ)<p.d)] at hi
  rw [← eq]
  apply congrArg (fun t : ℝ => (t : EReal))
  rcases le_max_iff.mp ht' with h|h <;> nlinarith

variable (𝕜) {d : ℕ}
def index (hd : 3 ≤ d) : Plan := ⟨d,1,Or.inr ⟨rfl,hd⟩⟩

theorem exact_of_finite (hd : 3 ≤ d) (ht : Extrema.gamma 𝕜 d ≠ ⊤)
    (c : OrthonormalBasis (Fin d) 𝕜 (plane 𝕜 d)) :
    Extrema.gamma 𝕜 d = (((d:ℝ)*iso (p := index hd) c-1 : ℝ) : EReal) :=
  comparison (p := index hd) c (Extrema.gamma 𝕜 d) ht (Extrema.gamma_lower 𝕜 hd)
    (fun _ => Ratio.target) (fun _ => GammaBounds.fix_target hd)

theorem complex (hd : 3 ≤ d) (c : OrthonormalBasis (Fin d) ℂ (plane ℂ d)) :
    Extrema.gamma ℂ d = (((d:ℝ)*iso (p := index hd) c-1 : ℝ) : EReal) :=
  exact_of_finite ℂ hd (Growth.finite ℂ (index hd)
    (by simpa [Plan.a,index] using Dirichlet.complex_shape)).1 c

theorem real_large (hd : 4 ≤ d) (c : OrthonormalBasis (Fin d) ℝ (plane ℝ d)) :
    Extrema.gamma ℝ d = (((d:ℝ)*iso (p := index (by omega : 3 ≤ d)) c-1 : ℝ) : EReal) :=
  exact_of_finite ℝ (d := d) (by omega) (Growth.finite ℝ ⟨d,2,Or.inl ⟨rfl,hd⟩⟩
    (by simpa [Plan.a] using Dirichlet.real_shape)).1 c

theorem real (hd : 3 ≤ d) (c : OrthonormalBasis (Fin d) ℝ (plane ℝ d)) :
    Extrema.gamma ℝ d = (((d:ℝ)*iso (p := index hd) c-1 : ℝ) : EReal) := by
  by_cases h : d = 3
  · subst d
    exact exact_of_finite ℝ hd (ne_top_of_le_ne_top (EReal.coe_ne_top _) RealAnchor.finite) c
  · exact real_large (by omega) c

end ProjectiveMomentLifting.ProjectiveCost
