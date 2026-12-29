import ProjectiveMomentLifting.PlaneMoments
import Mathlib.Data.Nat.Choose.Bounds

/-! Moments of the squared radius with one or two real coordinates. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open Nat

def radial (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => radial a k * (2*(a+k))

theorem radial_bounds {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1) (i : ℕ) :
    (i.factorial:ℝ) ≤ radial a i ∧ radial a i ≤ 2^i*(i.factorial:ℝ) := by
  induction i with
  | zero => simp [radial]
  | succ i ih =>
    rw [radial,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have hfac : (0:ℝ) ≤ i.factorial := by positivity
    have hpos : (0:ℝ) ≤ 2*(a+i) := by linarith
    constructor
    · rw [mul_comm ((i:ℝ)+1)]
      exact mul_le_mul ih.1 (by linarith) (by positivity) (hfac.trans ih.1)
    · rw [show (2:ℝ)^i*2*((i+1:ℝ)*i.factorial) =
        (2^i*i.factorial)*(2*(1+i:ℝ)) by ring]
      exact mul_le_mul ih.2 (by linarith) hpos (by positivity)

theorem double_factorial (i : ℕ) :
    ((2*i).factorial:ℝ) ≤ 2^(2*i) * (i.factorial:ℝ)^2 := by
  have h : ((i+i).choose i:ℝ) ≤ 2^(i+i) := by
    by_cases hi : i = 0
    · simp [hi]
    exact_mod_cast (Nat.choose_le_two_pow (i+i) i (by omega)).le
  rw [two_mul,← Nat.add_choose_mul_factorial_mul_factorial,Nat.cast_mul,Nat.cast_mul,
    mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem radial_ratio {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1) {i : ℕ} (hpos : 1 ≤ i) :
    2 * radial a (4*i-1) ≤ (8^i * radial a i)^4 := by
  have hi : (4*i-1).factorial ≤ (4*i).factorial := Nat.factorial_le (by omega)
  have h₁ := (radial_bounds ha ha' (4*i-1)).2
  have h₂ : 2*(2:ℝ)^(4*i-1) ≤ 2^(4*i) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h₃ : ((4*i).factorial:ℝ) ≤ 2^(4*i) * (2^(2*i)*(radial a i)^2)^2 := by
    rw [show 4*i = 2*(2*i) by omega]
    refine (double_factorial (2*i)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
    exact (double_factorial i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (radial_bounds ha ha' i).1 2) (by positivity))
  have ht := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc] at ht
  refine ht.trans ((mul_le_mul h₂ ((show ((4*i-1).factorial:ℝ) ≤ (4*i).factorial by
    exact_mod_cast hi).trans h₃) (by positivity) (by positivity)).trans ?_)
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,show 3*i = i*3 by omega,
    show 4*i = i*4 by omega,show 2*i = i*2 by omega]
  simp only [pow_mul]
  exact le_of_eq (by ring)

theorem angular_constant : (Real.pi/2)^4 * 3 * 2^4 ≤ 2*(5:ℝ)^4 := by
  have h := pow_le_pow_left₀ (show 0 ≤ Real.pi/2 by positivity)
    (show Real.pi/2 ≤ 2 by linarith [Real.pi_le_four]) 4
  linarith

end ProjectiveMomentLifting.PlaneMoments
