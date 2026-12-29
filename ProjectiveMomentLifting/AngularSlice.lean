import ProjectiveMomentLifting.AngularAngles
import ProjectiveMomentLifting.AngularRows

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem cut_acc (a : Ct) (n : ℕ) (p : P) (l : List Ct) :
    (accumulateC a p l).take n = accumulateC a (p.take n) (l.take n) ∧
    (accumulateC a p l).drop n = accumulateC a (p.drop n) (l.drop n) := by
  induction n generalizing p l with
  | zero => simp [accumulateC]
  | succ n ih =>
    cases p with
    | nil => simp [accumulateC]
    | cons z p =>
      cases l with
      | nil => simpa [accumulateC] using ih p []
      | cons b l => simp [accumulateC,(ih p l).1,(ih p l).2]

theorem cut_grid (l : List Ct) (p : Grid) (n : ℕ) :
    (transformC l p []).take n = transformC l (p.map (·.take n)) [] ∧
    (transformC l p []).drop n = transformC l (p.map (·.drop n)) [] := by
  induction l generalizing p with
  | nil => cases p <;> simp [transformC]
  | cons a l ih =>
    cases p with
    | nil => simp [transformC]
    | cons b p =>
      simp only [transformC,List.map_cons,(cut_acc a n b _).1,(cut_acc a n b _).2,
        (ih p).1,(ih p).2,and_self]

def strip (i n : ℕ) := transformC waveCode
  (((weight 64 radials).map (·.drop i)).map (·.take n)) []

theorem strip_eq (i n : ℕ) : strip i n =
    ((transformC waveCode (weight 64 radials) []).drop i).take n := by
  rw [(cut_grid _ _ i).2,(cut_grid _ _ n).1]
  rfl

end ProjectiveMomentLifting.JointBound.Sector
