import ProjectiveMomentLifting.BlockAssembly
import ProjectiveMomentLifting.BlockFamilies
import ProjectiveMomentLifting.AxisPeel
import ProjectiveMomentLifting.LocalThree

/-! Three-dimensional oscillation budgets for bounded Borel projective data.
The input is the degree-two extension to the ambient Hilbert space.
Use `packingThree_eq` to express the budget as a supremum over finite families. -/

noncomputable section
namespace ProjectiveMomentLifting.Block
open Module
open scoped InnerProductSpace Classical

section
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {F : E → ℝ}

private theorem approximate (hK : LocalThree.CoordinateFit 𝕜)
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : 𝕜) (x : E), F (a • x) = ‖a‖ ^ 2 * F x)
    (H : Submodule 𝕜 E) (hd : 3 ≤ finrank 𝕜 H) {A B : ℝ}
    (ha : ∀ s, Packing F H s → s ≤ A) (h : A < B) :
    ∃ S : E →L[𝕜] E, ∀ x ∈ H, |F x - RCLike.re ⟪x,S x⟫_𝕜| ≤ 40 * B * ‖x‖ ^ 2 := by
  obtain ⟨M,W,R,hM,hbnd,hw,d,ht,hr⟩ := reserve hd ha h
  have hpos : 0 ≤ R := ht 0 (.empty _)
  have hBM : M ≤ B := by linarith
  obtain ⟨T,L,hL⟩ := Axis.peel hw d (show 0 ≤ 2*M by linarith) (growth hb hs)
    (fun V hv dv => LocalThree.fit_le hK hd hv dv.le hm hb hs hbnd)
  let Y : Submodule 𝕜 E := H ⊓ Wᗮ
  by_cases hy : 3 ≤ finrank 𝕜 Y
  · obtain ⟨U,hU⟩ := approximate hK hm hb hs Y hy ht hr
    refine combine hBM T L hL U (fun y hY => ?_)
    exact (hU y hY).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · obtain ⟨U,hU⟩ := LocalThree.fit_le hK hd (show Y ≤ H from inf_le_left)
      (le_of_not_ge hy) hm hb hs hbnd
    refine combine hBM T L hL U (fun y hY => ?_)
    exact (hU y hY).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
termination_by finrank 𝕜 H
decreasing_by
  have hdim : 3 + finrank 𝕜 Y = finrank 𝕜 H := split_rank hw d
  exact lt_of_lt_of_eq (Nat.lt_add_of_pos_left (by decide : 0 < 3)) hdim

private theorem estimate (hK : LocalThree.CoordinateFit 𝕜) (hd : 3 ≤ finrank 𝕜 E)
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : 𝕜) (x : E), F (a • x) = ‖a‖ ^ 2 * F x) :
    distance 𝕜 F ≤ 40 * packingThree 𝕜 F ⊤ ∧
    40 * packingThree 𝕜 F ⊤ ≤ 80 * delta 𝕜 F := by
  constructor
  · apply distance_le_packingThree 𝕜 hb
    intro B hB
    exact approximate hK hm hb hs ⊤ (by rw [finrank_top]; exact hd)
      (fun _ hp => packing_le_packingThree hb hp) hB
  · linarith only [packingThree_le 𝕜 hb]

end

/-- The real three-dimensional packing estimate. -/
theorem real_estimate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} (hd : 3 ≤ finrank ℝ E)
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : ℝ) (x : E), F (a • x) = ‖a‖ ^ 2 * F x) :
    distance ℝ F ≤ 40 * packingThree ℝ F ⊤ ∧
    40 * packingThree ℝ F ⊤ ≤ 80 * delta ℝ F :=
  estimate LocalThree.realFit hd hm hb hs

/-- The complex three-dimensional packing estimate. -/
theorem complex_estimate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E → ℝ} (hd : 3 ≤ finrank ℂ E)
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : ℂ) (x : E), F (a • x) = ‖a‖ ^ 2 * F x) :
    distance ℂ F ≤ 40 * packingThree ℂ F ⊤ ∧
    40 * packingThree ℂ F ⊤ ≤ 80 * delta ℂ F :=
  estimate LocalThree.complexFit hd hm hb hs

end ProjectiveMomentLifting.Block
