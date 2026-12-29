import ProjectiveMomentLifting.GramMatrix
import ProjectiveMomentLifting.JointBound

noncomputable section
open Real Set ProjectiveMomentLifting.RealIntegral
namespace ProjectiveMomentLifting.JointBound.Angular

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000


theorem eval_result (x : ℝ) : evenEval x result = 3925365658460677765077579368025292800000000000000 * profile x := by
  unfold evenEval result qe profile harmonic
  simp only [ev]
  push_cast
  ring

end ProjectiveMomentLifting.JointBound.Angular
