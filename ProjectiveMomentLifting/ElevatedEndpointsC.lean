import ProjectiveMomentLifting.ElevatedSeedsC4Top
import ProjectiveMomentLifting.ElevatedSeedsC5Base
import ProjectiveMomentLifting.ElevatedSeedsC11Base
import ProjectiveMomentLifting.ElevatedSeedsC17Base
import ProjectiveMomentLifting.ElevatedSeedsC23Base

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

namespace Small
open Integral

theorem endpoints (d : ℕ) (hd : 5 ≤ d ∧ d ≤ 24) :
    Anchor d 0 ∧ Anchor d (2/(d+1)) := by
  have e : d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨seedC5Base, by push_cast; exact seedC5Top⟩
  · exact ⟨seedC6Base, by push_cast; exact seedC6Top⟩
  · exact ⟨seedC7Base, by push_cast; exact seedC7Top⟩
  · exact ⟨seedC8Base, by push_cast; exact seedC8Top⟩
  · exact ⟨seedC9Base, by push_cast; exact seedC9Top⟩
  · exact ⟨seedC10Base, by push_cast; exact seedC10Top⟩
  · exact ⟨seedC11Base, by push_cast; exact seedC11Top⟩
  · exact ⟨seedC12Base, by push_cast; exact seedC12Top⟩
  · exact ⟨seedC13Base, by push_cast; exact seedC13Top⟩
  · exact ⟨seedC14Base, by push_cast; exact seedC14Top⟩
  · exact ⟨seedC15Base, by push_cast; exact seedC15Top⟩
  · exact ⟨seedC16Base, by push_cast; exact seedC16Top⟩
  · exact ⟨seedC17Base, by push_cast; exact seedC17Top⟩
  · exact ⟨seedC18Base, by push_cast; exact seedC18Top⟩
  · exact ⟨seedC19Base, by push_cast; exact seedC19Top⟩
  · exact ⟨seedC20Base, by push_cast; exact seedC20Top⟩
  · exact ⟨seedC21Base, by push_cast; exact seedC21Top⟩
  · exact ⟨seedC22Base, by push_cast; exact seedC22Top⟩
  · exact ⟨seedC23Base, by push_cast; exact seedC23Top⟩
  · exact ⟨seedC24Base, by push_cast; exact seedC24Top⟩

theorem interpolate {a d : ℕ} (ha : 5 ≤ a ∧ a ≤ 24) (had : a ≤ d) :
    Anchor a (2/(d+1)) := by
  intro f hm C hc B hB
  have h₀ := (endpoints a ha).1 f hm C hc B hB
  have h₁ := (endpoints a ha).2 f hm C hc B hB
  have hp : 0 ≤ ((a:ℝ)+1)/(d+1) := by positivity
  have hq : 0 ≤ 1-((a:ℝ)+1)/(d+1) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (add_le_add_right (show (a:ℝ) ≤ d by exact_mod_cast had) _))
  unfold value3 at h₀ h₁ ⊢
  rw [show 2/((d:ℝ)+1) = 2/(a+1)*(((a:ℝ)+1)/(d+1)) by field_simp]
  linarith only [mul_le_mul_of_nonneg_left h₀ hq,mul_le_mul_of_nonneg_left h₁ hp]

end Small

end ProjectiveMomentLifting.Elevated
