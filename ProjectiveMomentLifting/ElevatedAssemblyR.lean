import ProjectiveMomentLifting.ElevatedEndpointsR

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

namespace RealRange
open Half

theorem all_blocks {d : ℕ} (hd : d = 6 ∨ 8 ≤ d) : Anchor d (3/(d+2)) := by
  obtain ⟨a,r,ha,eq⟩ : ∃ a r : ℕ, (a = 6 ∨ 8 ≤ a ∧ a ≤ 27) ∧ d = a+20*r := by
    rcases hd with hd|hd
    · exact ⟨6,0,Or.inl rfl,by omega⟩
    exact ⟨8+(d-8)%20,(d-8)/20,Or.inr ⟨by omega,by omega⟩,by omega⟩
  have b : Anchor a (3/(d+2)) := interpolate ha (by omega)
  have e : ∀ j : ℕ, Anchor (a+20*j) (3/(d+2)) := by
    intro j
    induction j with
    | zero => simpa using b
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      have u : (5:ℝ) ≤ ↑(a+20*j) := by exact_mod_cast (show 5 ≤ a+20*j by omega)
      have v := Block.join ih seedRRepeat (by linarith) (by norm_num)
      unfold Anchor
      push_cast at v ⊢
      convert v using 1 <;> ring
  exact (congrArg (fun i => Anchor i (3/(d+2))) eq).mpr (e r)

end RealRange

end ProjectiveMomentLifting.Elevated
