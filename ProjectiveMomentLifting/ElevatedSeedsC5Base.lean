import ProjectiveMomentLifting.ElevatedSmall
import ProjectiveMomentLifting.ElevatedDataC4Top
import ProjectiveMomentLifting.ElevatedDataC10Base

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

theorem seedC5Base : Anchor 5 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC5Base using 1 <;> norm_num

theorem seedC5Top : Anchor 5 (2/(5+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC5Top using 1 <;> norm_num

theorem seedC6Base : Anchor 6 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC6Base using 1 <;> norm_num

theorem seedC6Top : Anchor 6 (2/(6+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC6Top using 1 <;> norm_num

theorem seedC7Base : Anchor 7 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC7Base using 1 <;> norm_num

theorem seedC7Top : Anchor 7 (2/(7+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC7Top using 1 <;> norm_num

theorem seedC8Base : Anchor 8 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC8Base using 1 <;> norm_num

theorem seedC8Top : Anchor 8 (2/(8+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC8Top using 1 <;> norm_num

theorem seedC9Base : Anchor 9 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC9Base using 1 <;> norm_num

theorem seedC9Top : Anchor 9 (2/(9+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC9Top using 1 <;> norm_num

theorem seedC10Base : Anchor 10 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC10Base using 1 <;> norm_num

theorem seedC10Top : Anchor 10 (2/(10+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC10Top using 1 <;> norm_num

end Small

end ProjectiveMomentLifting.Elevated
