import ProjectiveMomentLifting.ElevatedLarge
import ProjectiveMomentLifting.ElevatedDataCRepeat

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

theorem seedCRepeat : Block 731077922867292000 78932845283292000 20 20 (-12) 20 0 := by
  convert of_certified (by decide) (by decide) (by decide) certCRepeat using 1 <;> norm_num

end Large

end ProjectiveMomentLifting.Elevated
