import ProjectiveMomentLifting.ElevatedSmall
import ProjectiveMomentLifting.ElevatedDataC10Base
import ProjectiveMomentLifting.ElevatedDataC14Base
import ProjectiveMomentLifting.ElevatedDataC16Base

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

theorem seedC11Base : Anchor 11 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC11Base using 1 <;> norm_num

theorem seedC11Top : Anchor 11 (2/(11+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC11Top using 1 <;> norm_num

theorem seedC12Base : Anchor 12 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC12Base using 1 <;> norm_num

theorem seedC12Top : Anchor 12 (2/(12+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC12Top using 1 <;> norm_num

theorem seedC13Base : Anchor 13 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC13Base using 1 <;> norm_num

theorem seedC13Top : Anchor 13 (2/(13+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC13Top using 1 <;> norm_num

theorem seedC14Base : Anchor 14 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC14Base using 1 <;> norm_num

theorem seedC14Top : Anchor 14 (2/(14+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC14Top using 1 <;> norm_num

theorem seedC15Base : Anchor 15 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC15Base using 1 <;> norm_num

theorem seedC15Top : Anchor 15 (2/(15+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC15Top using 1 <;> norm_num

theorem seedC16Base : Anchor 16 0 := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC16Base using 1 <;> norm_num

theorem seedC16Top : Anchor 16 (2/(16+1)) := by
  unfold Anchor
  convert of_certified (by decide) (by decide) (by decide) certC16Top using 1 <;> norm_num

end Small

end ProjectiveMomentLifting.Elevated
