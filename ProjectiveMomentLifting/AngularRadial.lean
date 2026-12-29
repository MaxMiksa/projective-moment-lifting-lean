import ProjectiveMomentLifting.AngularTransform

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def validMom (d : ℤ) : ℕ → P → Bool
  | _,[] => true
  | n,z::l => decide ((2*(n:ℤ)+1)*(2*n+3)*z = 2*d) && validMom d (n+1) l

theorem eval_cont (x : ℝ) (l : List T) : Continuous (fun z => evaluate x z l) := by
  induction l <;> simp only [evaluate] <;> fun_prop

theorem odd_zero (x : ℝ) : oddEval x zero = 0 := by simp [zero,oddEval,qe,ev]
theorem even_zero (x : ℝ) : evenEval x zero = 0 := by simp [zero,evenEval,qe,ev]

theorem contract_eq (x : ℝ) (d : ℤ) (n : ℕ) (w : P) (l : List T)
    (hw : validMom d n w = true) (hl : l.length ≤ w.length) :
    oddEval x (contract w l) = d * ∫ r in (0:ℝ)..1,
      (1-r^2)*r^(2*n)*evaluate x (r^2) l := by
  induction l generalizing n w with
  | nil => cases w <;> simp [contract,odd_zero,evaluate]
  | cons a l ih =>
    cases w with
    | nil => simp at hl
    | cons z w =>
      simp at hl
      simp only [validMom,Bool.and_eq_true,decide_eq_true_eq] at hw
      have hz : (z:ℝ) = d * ∫ r in (0:ℝ)..1, (1-r^2)*r^(2*n) := by
        rw [radial,← mul_div_assoc,eq_div_iff (by positivity)]
        have e := congrArg (fun z : ℤ => (z:ℝ)) hw.1
        push_cast at e
        linarith
      have f (r : ℝ) : (1-r^2)*r^(2*n)*evaluate x (r^2) (a::l) =
          (1-r^2)*r^(2*n)*oddEval x a + (1-r^2)*r^(2*(n+1))*evaluate x (r^2) l := by
        rw [evaluate,Nat.mul_add,pow_add]; ring
      rw [contract,odd_add,odd_sm,hz,ih _ _ hw.2 hl]
      simp_rw [f]
      have c := eval_cont x l
      rw [intervalIntegral.integral_add,intervalIntegral.integral_mul_const]
      · ring
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem products_eq (x : ℝ) (d : ℤ) (n : ℕ) (w : P) (l k : List T)
    (hw : validMom d n w = true) (hl : l.length + k.length ≤ w.length+1) :
    evenEval x (products k (matrix k.length w l)) = d * ∫ r in (0:ℝ)..1,
      (1-r^2)*r^(2*n)*evaluate x (r^2) l*evaluate x (r^2) k := by
  induction k generalizing n w with
  | nil => simp [products,even_zero,evaluate]
  | cons a k ih =>
    cases w with
    | nil =>
      have : l = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
      simp [this,matrix,products,evaluate,even_zero]
    | cons z w =>
      simp only [List.length_cons] at hl
      have hw' := hw
      simp only [validMom,Bool.and_eq_true] at hw'
      rw [List.length_cons,matrix,products,even_add,even_mul,contract_eq x d n _ _ hw
        (by simp; omega),ih _ _ hw'.2 (by omega)]
      have f (r : ℝ) : (1-r^2)*r^(2*n)*evaluate x (r^2) l*evaluate x (r^2) (a::k) =
          (1-r^2)*r^(2*n)*evaluate x (r^2) l*oddEval x a +
          (1-r^2)*r^(2*(n+1))*evaluate x (r^2) l*evaluate x (r^2) k := by
        rw [evaluate,Nat.mul_add,pow_add]; ring
      simp_rw [f]
      have c := eval_cont x l
      have c' := eval_cont x k
      rw [intervalIntegral.integral_add,intervalIntegral.integral_mul_const]
      · ring
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem radial_eq (x : ℝ) (hx : x ∈ Icc (0:ℝ) (π/6)) (d : ℤ) (w : P) (l : List T)
    (hl : transform (seq 0 65) (weight 64 radials) [] = l)
    (hw : validMom d 0 w = true) (hlen : l.length+l.length ≤ w.length+1) :
    evenEval x (products l (matrix l.length w l)) = (d:ℝ)*(12*4^64)^2 *
      ∫ r in (0:ℝ)..1, projection x r ^ 2 := by
  rw [products_eq x d 0 w l l hw hlen,mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  dsimp only
  rw [← mul_pow,projected x r hx hr,hl,mul_pow,sq_sqrt (by nlinarith [hr.1,hr.2] : 0 ≤ 1-r^2)]
  ring

end ProjectiveMomentLifting.JointBound.Sector
