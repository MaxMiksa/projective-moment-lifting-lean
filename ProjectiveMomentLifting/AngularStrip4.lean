import ProjectiveMomentLifting.AngularSlice

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096


set_option maxHeartbeats 8000000 in
theorem strip4 : strip 52 13 = (rows.drop 52).take 13 := by decide +kernel

end ProjectiveMomentLifting.JointBound.Sector
