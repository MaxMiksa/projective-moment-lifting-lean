import ProjectiveMomentLifting.AxisPolyDerivative

noncomputable section
namespace ProjectiveMomentLifting.AxisPoly
open Cyclic MeasureTheory Set
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

/-! Move multiplication by the radial coordinate from one factor
to the other. The zero mean starts the induction within each parity. -/

def product (n j : ℕ) := ∫ x in (0:ℝ)..1, L n x * L j x
def shift (n j : ℕ) := ∫ x in (0:ℝ)..1, x * L n x * L j x

theorem product_comm (n j : ℕ) : product n j = product j n := by
  simp only [product,mul_comm (L n _)]

theorem shift_comm (n j : ℕ) : shift n j = shift j n := by
  simp only [shift,mul_assoc,mul_comm (L n _)]

theorem times (n : ℕ) (x : ℝ) :
    (2*(n:ℝ)+1)*x*L n x = ((n:ℝ)+1)*L (n+1) x + n*L (n-1) x := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one]
    push_cast
    linarith [step n x]

theorem transfer (n j : ℕ) :
    (2*(n:ℝ)+1)*shift n j = ((n:ℝ)+1)*product (n+1) j + n*product (n-1) j := by
  have h (x : ℝ) : (2*(n:ℝ)+1)*(x*L n x*L j x) =
      ((n:ℝ)+1)*(L (n+1) x*L j x)+(n:ℝ)*(L (n-1) x*L j x) := by
    linear_combination L j x * times n x
  unfold shift product
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_add
    ((continuous_const.mul ((continuous_L _).mul (continuous_L _))).intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_L _).mul (continuous_L _))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem distinct (j n : ℕ) (h : j < n) (hp : n%2 = j%2) : product n j = 0 := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    cases j with
    | zero => simpa only [product,L_zero,mul_one] using even_mean hp h
    | succ j =>
      have e := transfer n j
      rw [ih j (by omega) (n+1) (by omega) (by omega),
        ih j (by omega) (n-1) (by omega) (by omega),mul_zero,mul_zero,add_zero] at e
      have s : shift n j = 0 := (mul_eq_zero.mp e).resolve_left (by positivity)
      have u := transfer j n
      have z : (j:ℝ)*product (j-1) n = 0 := by
        by_cases hj : j = 0
        · simp [hj]
        rw [product_comm,ih (j-1) (by omega) n (by omega) (by omega),mul_zero]
      rw [shift_comm,s,product_comm (j+1),z,mul_zero,add_zero] at u
      exact (mul_eq_zero.mp u.symm).resolve_left (by positivity)

theorem diagonal (n : ℕ) : product n n = 1/(2*(n:ℝ)+1) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    have e := transfer n (n+1)
    have z : (n:ℝ)*product (n-1) (n+1) = 0 := by
      cases n with
      | zero => simp
      | succ n =>
        rw [product_comm,distinct _ _ (by omega) (by omega),mul_zero]
    rw [z,add_zero] at e
    have u := transfer (n+1) n
    rw [shift_comm,distinct n (n+1+1) (by omega) (by omega),Nat.succ_sub_one,
      mul_zero,zero_add,ih] at u
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    rw [← e]
    have d : 0 < 2*(n:ℝ)+1 := by positivity
    have d' : 0 < 2*((n+1:ℕ):ℝ)+1 := by positivity
    rw [← mul_div_assoc,eq_div_iff d'.ne']
    rw [← mul_div_assoc,eq_div_iff d.ne'] at u
    push_cast at u ⊢
    linarith

theorem orthogonal (k j : ℕ) :
    (∫ r in (0:ℝ)..1, P k (r^2)*P j (r^2)) =
      if j=k then 1/(4*(k:ℝ)+1) else 0 := by
  have h : (∫ r in (0:ℝ)..1, P k (r^2)*P j (r^2)) = product (2*k) (2*j) := by
    simp only [product,L_even]
  rw [h]
  split
  · subst j
    rw [diagonal]
    push_cast
    ring
  · rcases lt_or_gt_of_ne (by assumption : j ≠ k) with u|u
    · exact distinct _ _ (by omega) (by omega)
    · rw [product_comm]
      exact distinct _ _ (by omega) (by omega)

end ProjectiveMomentLifting.AxisPoly
