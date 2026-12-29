import ProjectiveMomentLifting.ElevatedFour
import ProjectiveMomentLifting.ElevatedDataC4Top

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

namespace Four
open Integral

theorem seedC4Top : Anchor 4 (2/(4+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC4Top using 1 <;> norm_num

end Four

end ProjectiveMomentLifting.Elevated
