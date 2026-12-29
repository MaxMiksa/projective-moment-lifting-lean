import ProjectiveMomentLifting.ElevatedSeedsRRepeat
import ProjectiveMomentLifting.ElevatedSeedsR6Base
import ProjectiveMomentLifting.ElevatedSeedsR13Base
import ProjectiveMomentLifting.ElevatedSeedsR19Base
import ProjectiveMomentLifting.ElevatedSeedsR25Base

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

theorem endpoints (d : ℕ) (hd : d = 6 ∨ 8 ≤ d ∧ d ≤ 27) :
    Anchor d 0 ∧ Anchor d (3/(d+2)) := by
  have e : d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 ∨ d = 27 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨seedR6Base, by push_cast; exact seedR6Top⟩
  · exact ⟨seedR8Base, by push_cast; exact seedR8Top⟩
  · exact ⟨seedR9Base, by push_cast; exact seedR9Top⟩
  · exact ⟨seedR10Base, by push_cast; exact seedR10Top⟩
  · exact ⟨seedR11Base, by push_cast; exact seedR11Top⟩
  · exact ⟨seedR12Base, by push_cast; exact seedR12Top⟩
  · exact ⟨seedR13Base, by push_cast; exact seedR13Top⟩
  · exact ⟨seedR14Base, by push_cast; exact seedR14Top⟩
  · exact ⟨seedR15Base, by push_cast; exact seedR15Top⟩
  · exact ⟨seedR16Base, by push_cast; exact seedR16Top⟩
  · exact ⟨seedR17Base, by push_cast; exact seedR17Top⟩
  · exact ⟨seedR18Base, by push_cast; exact seedR18Top⟩
  · exact ⟨seedR19Base, by push_cast; exact seedR19Top⟩
  · exact ⟨seedR20Base, by push_cast; exact seedR20Top⟩
  · exact ⟨seedR21Base, by push_cast; exact seedR21Top⟩
  · exact ⟨seedR22Base, by push_cast; exact seedR22Top⟩
  · exact ⟨seedR23Base, by push_cast; exact seedR23Top⟩
  · exact ⟨seedR24Base, by push_cast; exact seedR24Top⟩
  · exact ⟨seedR25Base, by push_cast; exact seedR25Top⟩
  · exact ⟨seedR26Base, by push_cast; exact seedR26Top⟩
  · exact ⟨seedR27Base, by push_cast; exact seedR27Top⟩

theorem interpolate {a d : ℕ} (ha : a = 6 ∨ 8 ≤ a ∧ a ≤ 27) (had : a ≤ d) :
    Anchor a (3/(d+2)) := by
  intro f hm C hc B hB
  have h₀ := (endpoints a ha).1 f hm C hc B hB
  have h₁ := (endpoints a ha).2 f hm C hc B hB
  have hp : 0 ≤ ((a:ℝ)+2)/(d+2) := by positivity
  have hq : 0 ≤ 1-((a:ℝ)+2)/(d+2) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (add_le_add_right (show (a:ℝ) ≤ d by exact_mod_cast had) _))
  unfold value3 at h₀ h₁ ⊢
  rw [show 3/((d:ℝ)+2) = 3/(a+2)*(((a:ℝ)+2)/(d+2)) by field_simp]
  linarith only [mul_le_mul_of_nonneg_left h₀ hq,mul_le_mul_of_nonneg_left h₁ hp]

end RealRange

end ProjectiveMomentLifting.Elevated
