import ProjectiveMomentLifting.AngularProjection
import ProjectiveMomentLifting.AngularForm

/-!
A strict upper bound for the real double triangle.

The positive triangular polynomial uses integer weights without a common
normalization. The reflected marginal is controlled in mean square. The
remaining estimate integrates the squared alternating projection over a
single angular sector. Its radial Gram form is computed in five blocks.

The large integers are signed polynomial evaluations at a power of two.
Each evaluation carries a bound on the sum of absolute coefficients.
The uniqueness lemma therefore recovers an identity at every real argument,
not just equality at the chosen evaluation point. The final integration
uses a finite sine moment recurrence with a bounded remainder.
-/

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096


theorem finite_check : fits encodedGram answer = true := by
  unfold encodedGram
  rw [grid_eq]
  exact form_check

theorem real_double_triangle :
    TrineBounds.projectiveCost ℝ < ((600000000032/100000000000:ℝ) : EReal) :=
  ceiling_of_norm (norm_of_gram (fit_sound encoded_ok finite_check))

end ProjectiveMomentLifting.JointBound.Sector
