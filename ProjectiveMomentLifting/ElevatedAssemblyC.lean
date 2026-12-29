import ProjectiveMomentLifting.ElevatedEndpointsC
import ProjectiveMomentLifting.ElevatedSeedsCRepeat

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

namespace Large
open Integral

/-- Increase both masses by the same amount. A pair in the wrong order
can be replaced by a diagonal pair without lowering the bound. -/
theorem pad {a : ℕ} {z : ℝ} (h : Small.Anchor a z) : Anchor a z := by
  intro f hm C hc B hb
  apply h f hm C hc B
  intro l k hl hk
  have h₁ := hb l k hl hk
  have h₂ := hb l l hl hl
  norm_num [cost] at h₁ h₂ ⊢
  linarith

theorem all_blocks {d : ℕ} (hd : 5 ≤ d) : Anchor d (2/(d+1)) := by
  obtain ⟨a,r,ha,eq⟩ : ∃ a r : ℕ, (5 ≤ a ∧ a ≤ 24) ∧ d = a+20*r := by
    exact ⟨5+(d-5)%20,(d-5)/20,⟨by omega,by omega⟩,by omega⟩
  have b : Anchor a (2/(d+1)) := pad (Small.interpolate ha (by omega))
  have e : ∀ j : ℕ, Anchor (a+20*j) (2/(d+1)) := by
    intro j
    induction j with
    | zero => simpa using b
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      have u : (5:ℝ) ≤ ↑(a+20*j) := by exact_mod_cast (show 5 ≤ a+20*j by omega)
      have v := Block.join ih seedCRepeat (by linarith) (by norm_num)
      unfold Anchor
      push_cast at v ⊢
      convert v using 1 <;> ring
  exact (congrArg (fun i => Anchor i (2/(d+1))) eq).mpr (e r)

end Large

end ProjectiveMomentLifting.Elevated
