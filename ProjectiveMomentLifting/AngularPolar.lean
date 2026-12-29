import ProjectiveMomentLifting.AngularLift
import ProjectiveMomentLifting.AngularBlock0
import ProjectiveMomentLifting.AngularBlock1
import ProjectiveMomentLifting.AngularBlock2
import ProjectiveMomentLifting.AngularBlock3
import ProjectiveMomentLifting.AngularBlock4

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096


def radials : Grid := block0 ++ block1 ++ block2 ++ block3 ++ block4

theorem sub_append (n : ℕ) (p q : Grid) :
    substitute n (p ++ q) = substitute n p ++ substitute (n+p.length) q := by
  induction p generalizing n with
  | nil => simp [substitute]
  | cons a l ih =>
    simp only [List.cons_append,substitute,ih,List.length_cons]
    rw [show n+1+l.length = n+(l.length+1) by omega]

theorem radials_eq : substitute 0 lifted = radials := by
  have e : lifted = input0 ++ (input1 ++ (input2 ++ (input3 ++ input4))) := by decide +kernel
  rw [e,sub_append,sub_append,sub_append,sub_append]
  change substitute 0 input0 ++ (substitute 13 input1 ++ (substitute 26 input2 ++
    (substitute 39 input3 ++ substitute 52 input4))) = _
  rw [sub0,sub1,sub2,sub3,sub4]
  simp only [radials,List.append_assoc]

end ProjectiveMomentLifting.JointBound.Sector
