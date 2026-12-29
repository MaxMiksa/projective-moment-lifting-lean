import ProjectiveMomentLifting.ElevatedRealRange
import ProjectiveMomentLifting.ElevatedDataRRepeat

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

theorem seedRRepeat : Block 651676930581877200 22822748625877200 20 10 (-3) 10 0 := by
  convert of_certified (by decide) (by decide) (by decide) certRRepeat using 1 <;> norm_num

end RealRange

end ProjectiveMomentLifting.Elevated
