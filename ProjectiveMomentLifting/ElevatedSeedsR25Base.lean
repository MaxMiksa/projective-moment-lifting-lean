import ProjectiveMomentLifting.ElevatedRealRange
import ProjectiveMomentLifting.ElevatedDataR24Top
import ProjectiveMomentLifting.ElevatedDataR25Top
import ProjectiveMomentLifting.ElevatedDataR26Base
import ProjectiveMomentLifting.ElevatedDataR26Top
import ProjectiveMomentLifting.ElevatedDataR27Base
import ProjectiveMomentLifting.ElevatedDataR27Top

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

theorem seedR25Base : Anchor 25 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR25Base using 1 <;> norm_num

theorem seedR25Top : Anchor 25 (3/(25+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR25Top using 1 <;> norm_num

theorem seedR26Base : Anchor 26 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR26Base using 1 <;> norm_num

theorem seedR26Top : Anchor 26 (3/(26+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR26Top using 1 <;> norm_num

theorem seedR27Base : Anchor 27 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR27Base using 1 <;> norm_num

theorem seedR27Top : Anchor 27 (3/(27+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR27Top using 1 <;> norm_num

end RealRange

end ProjectiveMomentLifting.Elevated
