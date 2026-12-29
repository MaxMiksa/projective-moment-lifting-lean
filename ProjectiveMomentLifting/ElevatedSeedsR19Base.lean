import ProjectiveMomentLifting.ElevatedRealRange
import ProjectiveMomentLifting.ElevatedDataR18Top
import ProjectiveMomentLifting.ElevatedDataR20Top
import ProjectiveMomentLifting.ElevatedDataR21Top
import ProjectiveMomentLifting.ElevatedDataR22Top
import ProjectiveMomentLifting.ElevatedDataR23Top
import ProjectiveMomentLifting.ElevatedDataR24Top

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

theorem seedR19Base : Anchor 19 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR19Base using 1 <;> norm_num

theorem seedR19Top : Anchor 19 (3/(19+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR19Top using 1 <;> norm_num

theorem seedR20Base : Anchor 20 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR20Base using 1 <;> norm_num

theorem seedR20Top : Anchor 20 (3/(20+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR20Top using 1 <;> norm_num

theorem seedR21Base : Anchor 21 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR21Base using 1 <;> norm_num

theorem seedR21Top : Anchor 21 (3/(21+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR21Top using 1 <;> norm_num

theorem seedR22Base : Anchor 22 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR22Base using 1 <;> norm_num

theorem seedR22Top : Anchor 22 (3/(22+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR22Top using 1 <;> norm_num

theorem seedR23Base : Anchor 23 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR23Base using 1 <;> norm_num

theorem seedR23Top : Anchor 23 (3/(23+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR23Top using 1 <;> norm_num

theorem seedR24Base : Anchor 24 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR24Base using 1 <;> norm_num

theorem seedR24Top : Anchor 24 (3/(24+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR24Top using 1 <;> norm_num

end RealRange

end ProjectiveMomentLifting.Elevated
