import ProjectiveMomentLifting.SignalReal
import ProjectiveMomentLifting.SignalComplex

/-! The real and complex tests and their fixed length consequences. -/

namespace ProjectiveMomentLifting.Signal
open Set

variable {ψ : ℝ → ℝ} {d : ℕ}

theorem Shape.three (h : Shape d ψ) (l : List ℝ) (hl : l.length = 3)
    (hp : ∀ t ∈ l, 0 ≤ t) (hs : l.sum = 1) :
    0 ≤ (l.map ψ).sum ∧ (l.map ψ).sum ≤ 2 := by
  have k := h.bounds l hp hs (Or.inl hl)
  norm_num [hl] at k
  exact k

theorem Shape.four (h : Shape 4 ψ) (l : List ℝ) (hl : l.length = 4)
    (hp : ∀ t ∈ l, 0 ≤ t) (hs : l.sum = 1) :
    0 ≤ (l.map ψ).sum ∧ (l.map ψ).sum ≤ 3 := by
  have k := h.bounds l hp hs (Or.inr ⟨rfl,hl⟩)
  norm_num [hl] at k
  exact k

end ProjectiveMomentLifting.Signal
