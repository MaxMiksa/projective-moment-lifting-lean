import ProjectiveMomentLifting.AngularStrip0
import ProjectiveMomentLifting.AngularStrip1
import ProjectiveMomentLifting.AngularStrip2
import ProjectiveMomentLifting.AngularStrip3
import ProjectiveMomentLifting.AngularStrip4

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096


theorem assemble (a b : List Ct) (ha : a.length = 65) (hb : b.length = 65)
    (e0 : (a.drop 0).take 13 = (b.drop 0).take 13)
    (e1 : (a.drop 13).take 13 = (b.drop 13).take 13)
    (e2 : (a.drop 26).take 13 = (b.drop 26).take 13)
    (e3 : (a.drop 39).take 13 = (b.drop 39).take 13)
    (e4 : (a.drop 52).take 13 = (b.drop 52).take 13) : a = b := by
  have f (i : ℕ) (e : (a.drop i).take 13 = (b.drop i).take 13)
      (k : a.drop (i+13) = b.drop (i+13)) : a.drop i = b.drop i := by
    rw [← List.take_append_drop 13 (a.drop i),← List.take_append_drop 13 (b.drop i),
      e,List.drop_drop,List.drop_drop,k]
  have last : a.drop 65 = b.drop 65 := by rw [List.drop_eq_nil_of_le ha.le,List.drop_eq_nil_of_le hb.le]
  simpa using f 0 e0 (f 13 e1 (f 26 e2 (f 39 e3 (f 52 e4 last))))

theorem grid_eq : encodedGrid = rows := by
  have h : Related integralGrid encodedGrid := transform_ok (seq_ok 0 65) _
  refine assemble _ _ ((List.Forall₂.length_eq h).symm.trans size_grid) (by decide +kernel) ?_ ?_ ?_ ?_ ?_
  all_goals unfold encodedGrid; rw [angles_eq,← strip_eq]
  · exact strip0
  · exact strip1
  · exact strip2
  · exact strip3
  · exact strip4

end ProjectiveMomentLifting.JointBound.Sector
