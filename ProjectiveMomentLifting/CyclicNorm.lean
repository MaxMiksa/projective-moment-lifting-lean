import ProjectiveMomentLifting.CyclicOrthogonal

noncomputable section
namespace ProjectiveMomentLifting.Cyclic

def crossInt (b : List ℤ) (n : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c * highPrimitive n b + crossInt b (n+2) p

theorem cross_spec (p : List ℤ) (n : ℕ) (b : List ℤ) (hb : b.length ≤ 66) (hn : n + 2*p.length ≤ 66) :
    (∫ r in (0:ℝ)..1, r^n * ev r b * ev (r^2) p) =
      (crossInt b n p:ℝ)/highCommon := by
  induction p generalizing n with
  | nil => simp [ev, crossInt]
  | cons c p ih =>
    rw [List.length_cons, Nat.mul_succ] at hn
    have e (r : ℝ) : r^n * ev r b * ev (r^2) (c::p) =
        r^n * ev r b * c + r^(n+2) * ev r b * ev (r^2) p := by
      rw [ev, pow_add]; ring
    simp_rw [e]
    have hrad := continuous_ev b
    have hc : Continuous (fun r : ℝ => ev (r^2) p) := (continuous_ev p).comp (continuous_id'.pow 2)
    rw [intervalIntegral.integral_add
      ((((continuous_id'.pow n).mul hrad).mul continuous_const).intervalIntegrable _ _)
      ((((continuous_id'.pow (n+2)).mul hrad).mul hc).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, highPrimitive_spec b n (by omega),
      ih (n+2) (by omega), crossInt, Int.cast_add, Int.cast_mul]
    ring


def normCheck (k : ℕ) := decide
  (crossInt (interleave (leg k)) 0 (leg k) * (4*(k:ℤ)+1) = 4^(2*k)*highCommon)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem norm_checks : (List.range 33).all normCheck = true := by decide +kernel

theorem leg_norm (k : ℕ) (hk : k ≤ 32) :
    ip (fun t => ev t (leg k)) (fun t => ev t (leg k)) =
    4^(2*k)/(4*(k:ℝ)+1) := by
  have h := cross_spec (leg k) 0 (interleave (leg k))
    (by rw [interleave_length]; simp [leg]; omega) (by simp [leg]; omega)
  simp only [pow_zero, one_mul, ev_interleave] at h
  unfold ip
  rw [h, div_eq_div_iff highCommon_pos.ne' (by positivity)]
  have e := of_decide_eq_true (List.all_eq_true.mp norm_checks k (List.mem_range.mpr (by omega)))
  exact_mod_cast e

theorem leg_orthogonal {k j : ℕ} (hk : k ≤ 32) (hj : j < k) :
    ip (fun t => ev t (leg k)) (fun t => ev t (leg j)) = 0 := by
  have h := low_ev (leg j)
  rw [show (leg j).length = j+1 by simp [leg]] at h
  exact (h.mono hj).2 _ (continuous_ev _) (leg_ann _ hk)

end ProjectiveMomentLifting.Cyclic
