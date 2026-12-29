import ProjectiveMomentLifting.AngularPart0
import ProjectiveMomentLifting.AngularPart1
import ProjectiveMomentLifting.AngularPart2
import ProjectiveMomentLifting.AngularPart3
import ProjectiveMomentLifting.AngularPart4

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem sum_assoc (a b c : Ct) : sumC a (sumC b c) = sumC (sumC a b) c := by
  simp only [sumC,ca,cp,add_assoc]

theorem pieces (n m : ℕ) (w : P) (a b u : List Ct) (ha : a.length = n) (hw : n ≤ w.length) :
    productsC (a++b) (matrixC (n+m) w u) =
    sumC (productsC a (matrixC n w u)) (productsC b (matrixC m (w.drop n) u)) := by
  induction n generalizing a w with
  | zero =>
    simp at ha
    subst a
    simp [productsC,zero,embed,sumC,ca,cp,pack,enc,size]
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases w with
      | nil => simp at hw
      | cons z w =>
        simp at ha hw
        rw [List.cons_append,Nat.succ_add,matrixC,productsC,ih w a ha hw,
          matrixC,productsC,List.drop_succ_cons,sum_assoc]

theorem regroup :
    productsC rows (matrixC 65 moments rows) =
    (sumC partCode0 (sumC partCode1 (sumC partCode2 (sumC partCode3 partCode4)))) := by
  have h : rows = (group0 ++ (group1 ++ (group2 ++ (group3 ++ group4)))) := rfl
  conv => lhs; arg 1; rw [h]
  change productsC _ (matrixC 65 entries0 rows) = _
  rw [pieces 13 52 entries0 group0 _ _ rfl (by decide),
    part_eq0, show entries0.drop 13 = entries1 by rfl]
  rw [pieces 13 39 entries1 group1 _ _ rfl (by decide),
    part_eq1, show entries1.drop 13 = entries2 by rfl]
  rw [pieces 13 26 entries2 group2 _ _ rfl (by decide),
    part_eq2, show entries2.drop 13 = entries3 by rfl]
  rw [pieces 13 13 entries3 group3 _ _ rfl (by decide),
    part_eq3, show entries3.drop 13 = entries4 by rfl]
  rw [part_eq4]

theorem form_check : fits (productsC rows (matrixC 65 moments rows)) answer = true := by
  rw [regroup]
  decide +kernel

end ProjectiveMomentLifting.JointBound.Sector
