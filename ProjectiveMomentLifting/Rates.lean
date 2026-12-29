import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Optimization of the empirical compression estimate. -/
noncomputable section
namespace ProjectiveMomentLifting.Rates
open Real Filter Asymptotics
open scoped Topology

def rankCap (N : ℕ) := 2*N
def slots (N : ℕ) := (rankCap N)^2 + 1
def repeats (d N : ℕ) := (d - slots N) / rankCap N
def slack (d N : ℕ) := 36 * (slots N : ℝ) / repeats d N
def empirical (N : ℕ) := 153 * √((1 + log (2 * (N:ℝ))) / N)

def admissible (d N : ℕ) : Prop :=
  0 < N ∧ rankCap N ≤ d/2 ∧ 1 ≤ repeats d N ∧ slack d N ≤ 1

theorem sample_size {x : ℝ} (hx : 1440 ≤ x) {d : ℕ} (hd : (d:ℝ) = x^7)
    {N : ℕ} (hn : N = ⌊x^2⌋₊) :
    admissible d N ∧ slack d N ≤ 1440/x ∧ x^2/2 ≤ N ∧ 2*(N:ℝ) ≤ d := by
  have xp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hn₁ : (N:ℝ) ≤ x^2 := hn ▸ Nat.floor_le (sq_nonneg x)
  have hn₂ : x^2 < (N:ℝ)+1 := hn ▸ Nat.lt_floor_add_one _
  have hlo : x^2/2 ≤ (N:ℝ) := by nlinarith
  have hn₃ : 0 < N := by
    exact_mod_cast (show (0:ℝ) < N by nlinarith)
  have hm : (rankCap N : ℝ) = 2*(N:ℝ) := by simp [rankCap]
  have hs : (slots N : ℝ) ≤ 5*x^4 := by
    simp only [slots, Nat.cast_add, Nat.cast_one, Nat.cast_pow,hm]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg N) hn₁ 2,
      one_le_pow₀ h1 (n := 4)]
  have h4 : 20*x^4 ≤ (d:ℝ) := by
    rw [hd]
    have h3 : 20 ≤ x^3 := by nlinarith [pow_le_pow_right₀ h1 (show 1 ≤ (3:ℕ) by decide)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ x^4 by positivity)]
  have h2 : x^2 ≤ x^4 := pow_le_pow_right₀ h1 (by decide)
  have hs' : slots N ≤ d := by exact_mod_cast (show (slots N:ℝ) ≤ d by linarith)
  have hm' : rankCap N ≤ d/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact_mod_cast (show (rankCap N:ℝ)*2 ≤ d by linarith)
  have hm₀ : 0 < rankCap N := by unfold rankCap; omega
  have hf : (d:ℝ) - slots N < ((repeats d N:ℝ) + 1)*rankCap N := by
    rw [← Nat.cast_sub hs']
    exact_mod_cast Nat.lt_mul_div_succ (d - slots N) hm₀ |>.trans_eq (Nat.mul_comm _ _)
  have hn₄ : x^5 ≤ 4*(repeats d N:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn₁ (Nat.cast_nonneg (repeats d N))]
  have hn₅ : 1 ≤ repeats d N := by
    have : (0:ℝ) < repeats d N := by linarith [show 0 < x^5 by positivity]
    exact (show 0 < repeats d N by exact_mod_cast this)
  have hsl : slack d N ≤ 1440/x := by
    unfold slack
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < repeats d N from hn₅) : (0:ℝ) < repeats d N) xp]
    nlinarith [mul_le_mul_of_nonneg_right hs xp.le]
  exact ⟨⟨hn₃,hm',hn₅,hsl.trans ((div_le_one xp).mpr hx)⟩,hsl,hlo,by linarith⟩

theorem sample_error {x : ℝ} (hx : 1440 ≤ x) {d : ℕ} (hd : (d:ℝ) = x^7)
    (hl : 1 ≤ log d) {N : ℕ} (hn : N = ⌊x^2⌋₊) :
    admissible d N ∧ slack d N + empirical N ≤ 1746 * (√(log d) / x) := by
  obtain ⟨ha,hs,hN,hm⟩ := sample_size hx hd hn
  have hp : 0 < x := by linarith
  have hn' : (0:ℝ) < N := by exact_mod_cast ha.1
  have hl' : 0 ≤ log d := by linarith
  have hlog := log_le_log (by positivity : 0 < 2*(N:ℝ)) hm
  have hsq := sq_sqrt hl'
  have hb : √((1+log (2*(N:ℝ))) / N) ≤ 2*√(log d) / x := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hn' (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg x),
      mul_le_mul_of_nonneg_left hN hl', mul_le_mul_of_nonneg_right hl (sq_nonneg x),
      congrArg (fun z : ℝ => z * N) hsq]
  have hs' : 1440/x ≤ 1440 * (√(log d)/x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sqrt_nonneg (log d)]) hp.le
  refine ⟨ha,?_⟩
  unfold empirical
  rw [mul_div_assoc] at hb
  linarith

def rate (d : ℕ) := (d:ℝ)^(-(1/7):ℝ) * √(log d)

theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (1/2) (show (0:ℝ)<1/7 by norm_num)).tendsto_div_nhds_zero
  have he := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply he.congr'
  filter_upwards with d
  simp only [Function.comp_apply, rate, sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg d),
    div_eq_inv_mul]

theorem power_seven (d : ℕ) : (d:ℝ) = ((d:ℝ)^(1/7:ℝ))^7 := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
  norm_num

theorem compression_rate (C : ℕ → ℝ)
    (lower : ∀ᶠ d in atTop, 2 ≤ C d)
    (upper : ∀ d N, admissible d N → C d ≤ 2 + slack d N + empirical N) :
    (fun d => C d - 2) =O[atTop] rate := by
  refine IsBigO.of_bound 1746 ?_
  have hx := (tendsto_rpow_atTop (show (0:ℝ)<1/7 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hx.eventually (eventually_ge_atTop 1440),
    hl.eventually (eventually_ge_atTop 1),lower] with d hd hlog hc
  simp only [Function.comp_apply] at hd hlog
  obtain ⟨ha,he⟩ := sample_error hd (power_seven d) hlog rfl
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc), Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 1746))
  rw [rate,Real.rpow_neg (Nat.cast_nonneg d), ← div_eq_inv_mul]
  linarith [upper d _ ha]

theorem compression_limit (C : ℕ → ℝ)
    (lower : ∀ᶠ d in atTop, 2 ≤ C d)
    (upper : ∀ d N, admissible d N → C d ≤ 2 + slack d N + empirical N) :
    Tendsto C atTop (𝓝 2) := by
  have h := (compression_rate C lower upper).trans_tendsto rate_zero
  simpa using h.add (tendsto_const_nhds (x := (2:ℝ)))

end ProjectiveMomentLifting.Rates
