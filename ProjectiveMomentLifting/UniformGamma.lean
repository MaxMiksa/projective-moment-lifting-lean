import ProjectiveMomentLifting.UniformDual

/-! The actual supremum over finite frames of distinct equal-length rays. -/
noncomputable section
namespace ProjectiveMomentLifting.UniformFrame
open Simplex MeasureTheory
variable (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}

def restricted (d : ℕ) : EReal :=
  sSup {r | ∃ (f : plane 𝕜 d → ℝ) (η : ℝ) (n : ℕ) (w : Fin n → plane 𝕜 d),
    @Measurable _ ℝ (borel (plane 𝕜 d)) _ f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x) ∧ 0 < η ∧
    IsLUB (Extrema.errors 𝕜 d f) η ∧ IsParseval 𝕜 w ∧ Regular 𝕜 w ∧
    r = ((|(∑ i, ‖w i‖ ^ 2 * f (w i)) - 1| / η : ℝ) : EReal)}

theorem restricted_iff {G : ℝ} :
    restricted 𝕜 d ≤ (G : EReal) ↔ Target 𝕜 (plane 𝕜 d) d G := by
  unfold restricted
  constructor
  · intro h f η n v hm hp hs hη hl hv hr
    apply EReal.coe_le_coe_iff.mp
    apply le_trans _ h
    exact le_sSup ⟨f,η,n,v,hm,hp,hs,hη,hl,hv,hr,rfl⟩
  · intro h
    apply sSup_le
    rintro _ ⟨f,η,n,v,hm,hp,hs,hη,hl,hv,hr,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h f η v hm hp hs hη hl hv hr)

theorem identity (hd : 3 ≤ d)
    (h : ∀ G : ℝ, 0 ≤ G → (Target 𝕜 (plane 𝕜 d) d G ↔ Extrema.gamma 𝕜 d ≤ (G : EReal))) :
    restricted 𝕜 d = Extrema.gamma 𝕜 d := by
  have hp : ((0:ℝ) : EReal) < Extrema.gamma 𝕜 d :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by
      have : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith)) (Extrema.gamma_lower 𝕜 hd)
  have he (G : ℝ) (hg : 0 ≤ G) := (restricted_iff 𝕜).trans (h G hg)
  have hp' : ((0:ℝ) : EReal) < restricted 𝕜 d :=
    lt_of_not_ge (fun e => not_le_of_gt hp ((he 0 le_rfl).mp e))
  apply le_antisymm
  · apply le_of_not_gt
    intro bad
    obtain ⟨G,hG,hG'⟩ := EReal.exists_between_coe_real bad
    exact not_le_of_gt hG' ((he G (EReal.coe_lt_coe_iff.mp (hp.trans hG)).le).mpr hG.le)
  · apply le_of_not_gt
    intro bad
    obtain ⟨G,hG,hG'⟩ := EReal.exists_between_coe_real bad
    exact not_le_of_gt hG' ((he G (EReal.coe_lt_coe_iff.mp (hp'.trans hG)).le).mp hG.le)

theorem real_gamma (hd : 3 ≤ d) : restricted ℝ d = Extrema.gamma ℝ d :=
  identity ℝ hd (fun _ => real hd)

theorem complex_gamma (hd : 3 ≤ d) : restricted ℂ d = Extrema.gamma ℂ d :=
  identity ℂ hd (fun _ => complex hd)

end ProjectiveMomentLifting.UniformFrame
