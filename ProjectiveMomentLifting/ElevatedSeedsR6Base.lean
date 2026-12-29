import ProjectiveMomentLifting.ElevatedRealRange
import ProjectiveMomentLifting.ElevatedDataR6Base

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

theorem seedR6Base : Anchor 6 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR6Base using 1 <;> norm_num

theorem seedR6Top : Anchor 6 (3/(6+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR6Top using 1 <;> norm_num

theorem seedR8Base : Anchor 8 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR8Base using 1 <;> norm_num

theorem seedR8Top : Anchor 8 (3/(8+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR8Top using 1 <;> norm_num

theorem seedR9Base : Anchor 9 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR9Base using 1 <;> norm_num

theorem seedR9Top : Anchor 9 (3/(9+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR9Top using 1 <;> norm_num

theorem seedR10Base : Anchor 10 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR10Base using 1 <;> norm_num

theorem seedR10Top : Anchor 10 (3/(10+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR10Top using 1 <;> norm_num

theorem seedR11Base : Anchor 11 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR11Base using 1 <;> norm_num

theorem seedR11Top : Anchor 11 (3/(11+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR11Top using 1 <;> norm_num

theorem seedR12Base : Anchor 12 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR12Base using 1 <;> norm_num

theorem seedR12Top : Anchor 12 (3/(12+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR12Top using 1 <;> norm_num

end RealRange

end ProjectiveMomentLifting.Elevated
