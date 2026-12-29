import ProjectiveMomentLifting.CyclicTail
import ProjectiveMomentLifting.AxisPolyCore

noncomputable section
namespace ProjectiveMomentLifting.AxisPoly
open Cyclic MeasureTheory Set
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

theorem at_zero (k : ℕ) : P k 0 = (-1:ℝ)^k * central k / 4^k := by
  induction k with
  | zero =>
    rw [P_zero,central_eq]
    norm_num [Nat.centralBinom]
  | succ k ih =>
    have e := step (2*k) 0
    rw [show 2*k+2=2*(k+1) by omega,L_even,L_even,zero_pow (by decide : 2 ≠ 0),ih] at e
    have c : ((k:ℝ)+1)*(central (k+1):ℝ) = 2*(2*k+1)*(central k:ℝ) := by
      rw [central_eq,central_eq]
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast at e
    apply mul_left_cancel₀ (by positivity : 2*(k:ℝ)+2 ≠ 0)
    rw [e,pow_succ,pow_succ]
    simp only [mul_zero,zero_mul,zero_sub]
    rw [← mul_div_assoc, ← neg_div, ← mul_div_assoc,
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2*(-1:ℝ)^k*4^k*c

def agree (k : ℕ) : Bool :=
  ((row (2*k)).map (fun c => (4:ℤ)^k*c)) ==
    ((leg k).map (fun c => (fact (2*k):ℤ)*c))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem finite_agreement : (List.range 33).all agree = true := by decide +kernel

theorem P_eq {k : ℕ} (hk : k ≤ 32) (t : ℝ) : P k t = zonal k t := by
  have e := List.all_eq_true.mp finite_agreement k (List.mem_range.mpr (by omega))
  unfold agree at e
  have h := congrArg (ev t) (beq_iff_eq.mp e)
  rw [ev_scale,ev_scale,fact_eq] at h
  push_cast at h
  unfold P A zonal
  rw [div_eq_div_iff (by exact_mod_cast (Nat.factorial_pos (2*k)).ne') (by positivity)]
  linarith

end ProjectiveMomentLifting.AxisPoly
