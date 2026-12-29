import ProjectiveMomentLifting.ElevatedRealRange
import ProjectiveMomentLifting.ElevatedDataR6Base
import ProjectiveMomentLifting.ElevatedDataR13Top
import ProjectiveMomentLifting.ElevatedDataR16Top
import ProjectiveMomentLifting.ElevatedDataR18Top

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

theorem seedR13Base : Anchor 13 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR13Base using 1 <;> norm_num

theorem seedR13Top : Anchor 13 (3/(13+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR13Top using 1 <;> norm_num

theorem seedR14Base : Anchor 14 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR14Base using 1 <;> norm_num

theorem seedR14Top : Anchor 14 (3/(14+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR14Top using 1 <;> norm_num

theorem seedR15Base : Anchor 15 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR15Base using 1 <;> norm_num

theorem seedR15Top : Anchor 15 (3/(15+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR15Top using 1 <;> norm_num

theorem seedR16Base : Anchor 16 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR16Base using 1 <;> norm_num

theorem seedR16Top : Anchor 16 (3/(16+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR16Top using 1 <;> norm_num

theorem seedR17Base : Anchor 17 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR17Base using 1 <;> norm_num

theorem seedR17Top : Anchor 17 (3/(17+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR17Top using 1 <;> norm_num

theorem seedR18Base : Anchor 18 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR18Base using 1 <;> norm_num

theorem seedR18Top : Anchor 18 (3/(18+2)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certR18Top using 1 <;> norm_num

end RealRange

end ProjectiveMomentLifting.Elevated
