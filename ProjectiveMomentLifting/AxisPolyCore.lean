import ProjectiveMomentLifting.CyclicFunk

noncomputable section
namespace ProjectiveMomentLifting.AxisPoly
open Cyclic MeasureTheory Set
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

/-! Store the coefficients of the factorial multiple of each Legendre
polynomial. The odd rows omit one factor of the original variable.
This makes the even rows directly usable as latitude polynomials. -/

def row : ℕ → List ℤ
  | 0 => [1]
  | 1 => [1]
  | n+2 => combine (2*(n:ℤ)+3) (-((n:ℤ)+1)^2)
      (if n%2 = 0 then 0 :: row (n+1) else row (n+1)) (row n)

theorem length_combine (a b : ℤ) (p q : List ℤ) :
    (combine a b p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [combine]
  | cons u p ih =>
    cases q with
    | nil => simp [combine]
    | cons v q =>
      simp only [combine,List.length_cons,ih]
      omega

theorem row_length (n : ℕ) : (row n).length = n/2+1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ih' =>
    rw [row,length_combine,ih]
    split <;> simp only [List.length_cons,ih'] <;> omega

def A (n : ℕ) (t : ℝ) := ev t (row n) / (n.factorial:ℝ)
def P (k : ℕ) := A (2*k)
def L (n : ℕ) (x : ℝ) :=
  if n%2 = 0 then A n (x^2) else x*A n (x^2)

theorem continuous_A (n : ℕ) : Continuous (A n) :=
  (continuous_ev _).div_const _

theorem continuous_P (k : ℕ) : Continuous (P k) := continuous_A _

theorem continuous_L (n : ℕ) : Continuous (L n) := by
  unfold L
  split_ifs
  · exact (continuous_A _).comp (continuous_id'.pow _)
  · exact continuous_id'.mul ((continuous_A _).comp (continuous_id'.pow _))

@[simp] theorem A_zero (t : ℝ) : A 0 t = 1 := by simp [A,row,ev]
@[simp] theorem A_one (t : ℝ) : A 1 t = 1 := by simp [A,row,ev]

theorem P_zero (t : ℝ) : P 0 t = 1 := A_zero t
theorem P_one (t : ℝ) : P 1 t = (3*t-1)/2 := by
  norm_num [P,A,row,ev_combine,ev,Nat.factorial]
  ring

@[simp] theorem L_zero (x : ℝ) : L 0 x = 1 := by simp [L]
@[simp] theorem L_one (x : ℝ) : L 1 x = x := by simp [L]

theorem L_even (k : ℕ) (x : ℝ) : L (2*k) x = P k (x^2) := by
  simp [L,P]

theorem A_step (n : ℕ) (t : ℝ) :
    ((n:ℝ)+2)*A (n+2) t =
      (2*(n:ℝ)+3)*(if n%2=0 then t*A (n+1) t else A (n+1) t) -
        ((n:ℝ)+1)*A n t := by
  have h : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold A
  rw [row,ev_combine,Nat.factorial_succ,Nat.factorial_succ]
  split <;> (try simp only [ev,Int.cast_zero,zero_add]) <;> push_cast <;> field_simp <;> ring

theorem step (n : ℕ) (x : ℝ) :
    ((n:ℝ)+2)*L (n+2) x = (2*(n:ℝ)+3)*x*L (n+1) x - ((n:ℝ)+1)*L n x := by
  have h := A_step n (x^2)
  by_cases e : n%2 = 0
  · simp only [L,if_pos e,if_neg (show (n+1)%2 ≠ 0 by omega),
      if_pos (show (n+2)%2 = 0 by omega)] at h ⊢
    linear_combination h
  · simp only [L,if_neg e,if_pos (show (n+1)%2 = 0 by omega),
      if_neg (show (n+2)%2 ≠ 0 by omega)] at h ⊢
    linear_combination x*h

theorem L_at_one (n : ℕ) : L n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    rw [step,ih,ih']
    ring

theorem at_one (k : ℕ) : P k 1 = 1 := by
  simpa only [L_even,one_pow] using L_at_one (2*k)

end ProjectiveMomentLifting.AxisPoly
