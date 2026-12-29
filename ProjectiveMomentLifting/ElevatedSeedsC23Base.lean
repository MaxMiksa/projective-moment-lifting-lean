import ProjectiveMomentLifting.ElevatedSmall
import ProjectiveMomentLifting.ElevatedDataC23Base
import ProjectiveMomentLifting.ElevatedDataC23Top
import ProjectiveMomentLifting.ElevatedDataC24Base
import ProjectiveMomentLifting.ElevatedDataC24Top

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

theorem seedC23Base : Anchor 23 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC23Base using 1 <;> norm_num

theorem seedC23Top : Anchor 23 (2/(23+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC23Top using 1 <;> norm_num

theorem seedC24Base : Anchor 24 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC24Base using 1 <;> norm_num

theorem seedC24Top : Anchor 24 (2/(24+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC24Top using 1 <;> norm_num

end Small

end ProjectiveMomentLifting.Elevated
