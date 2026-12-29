import ProjectiveMomentLifting.CyclicWeights
import ProjectiveMomentLifting.RealIntegral

noncomputable section
namespace ProjectiveMomentLifting.Cyclic

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem central_eq (k : ℕ) : central k = (k.centralBinom:ℤ) := by
  unfold central bin Nat.centralBinom
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ 2*k)]
  simp only [fact_eq]

theorem central_decay (k : ℕ) (hk : 33 ≤ k) : 10*central k ≤ (4:ℤ)^k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [central_eq] at ih ⊢
    have e : ((k:ℤ)+1) * ((k+1).centralBinom:ℤ) = 2*(2*k+1)*(k.centralBinom:ℤ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℤ)+1)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (k:ℤ)+1),
      Int.natCast_nonneg k.centralBinom]

theorem freq_pos (j : ℕ) : 0 ≤ frequency j := by
  unfold frequency
  split <;> norm_num

theorem positive_sum (f : ℕ → ℤ) (h : ∀ i, 0 ≤ f i) (n : ℕ) : 0 ≤ totalInt f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (h n)

theorem multiplier_lower {k : ℕ} (hk : 33 ≤ k) : 16/25 ≤ multiplier k := by
  have c := central_decay k hk
  have cp : 0 ≤ central k := by rw [central_eq]; positivity
  have a : -central k ≤ (-1:ℤ)^k * central k := by
    have h : |(-1:ℤ)^k| ≤ 1 := by simp [abs_pow]
    simpa using mul_le_mul_of_nonneg_right (abs_le.mp h).1 cp
  have l : 4*(4:ℤ)^k ≤ 5*(4^k+2*(-1:ℤ)^k*central k) := by linarith
  have s := pow_le_pow_left₀ (by positivity) l 2
  have aux : 0 ≤ totalInt (fun i => frequency (i+1)*central (k-2*(i+1))*central (k+2*(i+1))) (k/2) :=
    positive_sum _ (fun i => mul_nonneg (mul_nonneg (freq_pos _) (by rw [central_eq]; positivity))
      (by rw [central_eq]; positivity)) _
  have e : 16 * (1000 * (4:ℤ)^(2*k)) ≤ multiplierNum k * 25 := by
    rw [two_mul, pow_add, multiplierNum]
    linarith
  rw [multiplier, div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast e

theorem inverse_bound {k : ℕ} (hk : 33 ≤ k) : 1 / multiplier k ≤ 25/16 := by
  have h := multiplier_lower hk
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end ProjectiveMomentLifting.Cyclic
