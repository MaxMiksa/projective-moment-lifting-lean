import ProjectiveMomentLifting.ElevatedSmall
import ProjectiveMomentLifting.ElevatedDataC16Base
import ProjectiveMomentLifting.ElevatedDataC17Top
import ProjectiveMomentLifting.ElevatedDataC18Top
import ProjectiveMomentLifting.ElevatedDataC19Top
import ProjectiveMomentLifting.ElevatedDataC20Top
import ProjectiveMomentLifting.ElevatedDataC21Base
import ProjectiveMomentLifting.ElevatedDataC21Top
import ProjectiveMomentLifting.ElevatedDataC22Base
import ProjectiveMomentLifting.ElevatedDataC22Top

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

theorem seedC17Base : Anchor 17 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC17Base using 1 <;> norm_num

theorem seedC17Top : Anchor 17 (2/(17+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC17Top using 1 <;> norm_num

theorem seedC18Base : Anchor 18 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC18Base using 1 <;> norm_num

theorem seedC18Top : Anchor 18 (2/(18+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC18Top using 1 <;> norm_num

theorem seedC19Base : Anchor 19 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC19Base using 1 <;> norm_num

theorem seedC19Top : Anchor 19 (2/(19+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC19Top using 1 <;> norm_num

theorem seedC20Base : Anchor 20 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC20Base using 1 <;> norm_num

theorem seedC20Top : Anchor 20 (2/(20+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC20Top using 1 <;> norm_num

theorem seedC21Base : Anchor 21 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC21Base using 1 <;> norm_num

theorem seedC21Top : Anchor 21 (2/(21+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC21Top using 1 <;> norm_num

theorem seedC22Base : Anchor 22 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC22Base using 1 <;> norm_num

theorem seedC22Top : Anchor 22 (2/(22+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC22Top using 1 <;> norm_num

end Small

end ProjectiveMomentLifting.Elevated
