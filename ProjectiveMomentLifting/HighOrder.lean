import ProjectiveMomentLifting.Rates

noncomputable section
namespace ProjectiveMomentLifting.HighOrder
open Real Filter Asymptotics
open scoped Topology

/-- Absorb the inhomogeneous term in the triangular inversion. -/
theorem absorption (j : ℕ) (hj : 2 ≤ j) :
    100*(j:ℝ)*8^j + 20*128^(j-1) ≤ 128^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have hk : (2:ℝ) ≤ k := by exact_mod_cast h
    have h₁ : (128:ℝ)^k = 128*128^(k-1) := by
      conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ k by omega),pow_succ,mul_comm]
    have h₂ : 0 ≤ (100*(k:ℝ)*8^k : ℝ) := by positivity
    rw [Nat.cast_succ,pow_succ, Nat.add_sub_cancel, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ (8:ℝ)^k by positivity)]

theorem inversion {j : ℕ} {b : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u) (h₀ : b 0 = 0)
    (h₁ : b 1 = 0)
    (step : ∀ i, 2 ≤ i → i ≤ j → ∀ M : ℝ, 0 ≤ M → (∀ k < i, |b k| ≤ M) →
      |b i| ≤ 100*(i:ℝ)*8^i*u + 20*M) :
    ∀ i ≤ j, |b i| ≤ 128^i * u := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : 2 ≤ i
    · refine (step i h hi (128^(i-1)*u) (by positivity) ?_).trans ?_
      · intro k hk
        exact (ih k hk (by omega)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) hu)
      · rw [← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (absorption i h) hu
    · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
        simp only [h₀,h₁,abs_zero] <;> positivity

structure Plan where
  d : ℕ
  n : ℕ
  j : ℕ
  field : n = 1 ∨ n = 2
  order : 2 ≤ j
  threshold : 120*j^2 ≤ d

namespace Plan
variable (p : Plan)
def k := (p.d + p.n*p.j) / (1+p.n*p.j)
def r := (p.d + p.n*p.j) % (1+p.n*p.j)
def z := p.d - p.k - p.r
def L : ℝ := ((p.d:ℝ)-1)/p.z

theorem counts : p.k + p.r + p.z = p.d ∧ p.r ≤ 2*p.j ∧
    0 < p.z ∧ (1+p.n*p.j)*p.z = p.n*p.j*(p.d-1-p.r) := by
  have hj := p.order
  have hd := p.threshold
  have hr : p.r ≤ p.n*p.j := by
    have h : p.r < 1+p.n*p.j := Nat.mod_lt _ (by omega)
    omega
  have he : p.r + (1+p.n*p.j)*p.k = p.d + p.n*p.j := Nat.mod_add_div _ _
  have hb : p.j ≤ p.n*p.j ∧ p.n*p.j ≤ 2*p.j := by
    rcases p.field with h | h <;> rw [h] <;> omega
  have h₀ : 1 + p.r < p.d := by nlinarith
  have hk : 1 < p.k := by nlinarith
  have h₁ : p.k + p.r + p.n*p.j*(p.k-1) = p.d := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left (p.n*p.j) (show 1 ≤ p.k by omega)
    simp only [mul_one] at this
    rw [add_mul,one_mul] at he
    omega
  have hz : p.z = p.n*p.j*(p.k-1) := by unfold z; omega
  refine ⟨by omega, by omega, by rw [hz]; exact Nat.mul_pos (by omega) (by omega), ?_⟩
  have hm : p.d-1-p.r = (1+p.n*p.j)*(p.k-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left (1+p.n*p.j) (show 1 ≤ p.k by omega)
    simp only [mul_one] at this
    omega
  rw [hz,hm]
  ring

theorem bound : 0 < p.L ∧ p.L ≤ 1+3/(p.j:ℝ) ∧
    p.L * ((p.k:ℝ)+2*p.r) ≤ 5*p.d := by
  obtain ⟨he,hr,hz,hc⟩ := p.counts
  have hj : (2:ℝ) ≤ p.j := by exact_mod_cast p.order
  have hd : 120*(p.j:ℝ)^2 ≤ p.d := by exact_mod_cast p.threshold
  have hrr : (p.r:ℝ) ≤ 2*p.j := by exact_mod_cast hr
  have he' : (p.k:ℝ)+p.r+p.z = p.d := by exact_mod_cast he
  have hz' : (0:ℝ) < p.z := by exact_mod_cast hz
  have hn : (1:ℝ) ≤ p.n := by exact_mod_cast (show 1 ≤ p.n by have := p.field; omega)
  have hj' : (0:ℝ) < p.j := by linarith
  have hc' : (1+(p.n:ℝ)*p.j)*p.z = (p.n:ℝ)*p.j*(p.d-1-p.r:ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast [Nat.cast_sub (show p.r ≤ p.d-1 by omega), Nat.cast_sub (show 1 ≤ p.d by omega)] at h
    exact h
  have hz₀ : (p.d:ℝ)-1-p.r-p.z ≥ 0 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < (p.n:ℝ)*p.j by positivity)
    nlinarith
  have ht : (p.j:ℝ)*(p.d-1-p.r-p.z:ℝ) ≤ p.z := by
    nlinarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hj'.le hz₀)]
  have hz₁ : (p.d:ℝ)-1-p.r ≤ 2*p.z := by nlinarith
  have hp : 0 < p.L := div_pos (by nlinarith) hz'
  have hl : p.L ≤ 1+3/(p.j:ℝ) := by
    rw [L,div_le_iff₀ hz', add_mul,one_mul,div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hj']
    nlinarith [mul_le_mul_of_nonneg_right hrr hj'.le]
  refine ⟨hp,hl,?_⟩
  have h₅ : p.L ≤ 5/2 := hl.trans (by
    rw [← le_sub_iff_add_le', div_le_iff₀ hj']; linarith)
  nlinarith [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ (p.k:ℝ)+2*p.r by positivity),
    Nat.cast_nonneg (α := ℝ) p.k]

end Plan

def upper (p : Plan) :=
  2*(p.d:ℝ)*p.L + 1 + p.L*((p.k:ℝ)+2*p.r)*128^p.j / (p.d:ℝ)^(1/4:ℝ)

theorem log_base : 1 ≤ log 128 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  rw [show (128:ℝ) = 2^7 by norm_num, log_pow]
  norm_num at h ⊢
  linarith

theorem choose_plan (d n : ℕ) (hn : n = 1 ∨ n = 2)
    (hx : 120 ≤ (d:ℝ)^(1/8:ℝ)) (hlog : 16*log 128 ≤ log d) :
    ∃ p : Plan, p.d = d ∧ p.n = n ∧
    upper p ≤ 2*(d:ℝ) + (96*log 128 + 41) * ((d:ℝ) / log d) := by
  let x := (d:ℝ)^(1/8:ℝ)
  let j := ⌊log d / (8*log 128)⌋₊
  have hp : 0 < log 128 := by linarith [log_base]
  have hpos : 0 < log d := by linarith
  have hd : 0 < (d:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg d),log_zero] at hpos
    exact lt_irrefl _ hpos
  have hx₀ : 0 < x := by unfold x; positivity
  have hx₁ : 1 ≤ x := by unfold x; linarith
  have hdx : x^8 = (d:ℝ) := by
    unfold x
    rw [← rpow_mul_natCast hd.le]
    norm_num
  have hdx₂ : x^2 = (d:ℝ)^(1/4:ℝ) := by
    unfold x
    rw [← rpow_mul_natCast hd.le]
    norm_num
  have hj₁ : (j:ℝ) * (8*log 128) ≤ log d :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hj₂ : log d < ((j:ℝ)+1) * (8*log 128) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hj : 2 ≤ j := by
    apply Nat.le_floor
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hj₀ : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hj₃ : log d ≤ (j:ℝ) * (16*log 128) := by nlinarith
  have hlogx : log d ≤ 8*x := by
    have h := log_le_rpow_div hd.le (show (0:ℝ)<1/8 by norm_num)
    unfold x
    linarith
  have hjx : (j:ℝ) ≤ x := by nlinarith [mul_le_mul_of_nonneg_left log_base (Nat.cast_nonneg j)]
  have ht : 120*j^2 ≤ d := by
    have hx₂ : 120 ≤ x^6 := le_trans (show 120 ≤ x from hx) (by simpa using pow_le_pow_right₀ hx₁ (show 1 ≤ (6:ℕ) by decide))
    have : 120*(j:ℝ)^2 ≤ d := by
      rw [← hdx,show x^8=x^6*x^2 by ring]
      exact mul_le_mul hx₂ (pow_le_pow_left₀ (Nat.cast_nonneg _) hjx _) (sq_nonneg _) (by positivity)
    exact_mod_cast this
  let p : Plan := ⟨d,n,j,hn,hj,ht⟩
  have hex : (128:ℝ)^j ≤ x := by
    rw [← Real.rpow_natCast, rpow_def_of_pos (by norm_num)]
    unfold x
    rw [rpow_def_of_pos hd]
    apply exp_le_exp.mpr
    linarith
  have hjp : (0:ℝ)<j := by linarith
  have hdlog : 1 ≤ (d:ℝ) / log d := (one_le_div hpos).mpr (by linarith [log_le_sub_one_of_pos hd])
  have hjlog : (d:ℝ)/j ≤ 16*log 128*((d:ℝ)/log d) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hjp hpos]
    nlinarith [mul_le_mul_of_nonneg_left hj₃ hd.le]
  have hxlog : (d:ℝ)/x ≤ 8*((d:ℝ)/log d) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hx₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hlogx hd.le]
  have hm : 2*(d:ℝ)*p.L ≤ 2*d+6*((d:ℝ)/j) := by
    have hl : p.L ≤ 1+3/(j:ℝ) := p.bound.2.1
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*(d:ℝ))).trans_eq ?_
    ring
  have he : p.L*((p.k:ℝ)+2*p.r)*128^j / x^2 ≤ 5*((d:ℝ)/x) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul p.bound.2.2 hex (by positivity)
      (by positivity)) (sq_nonneg x)).trans_eq ?_
    change 5*(d:ℝ)*x/x^2 = _
    field_simp
    ring
  refine ⟨p,rfl,rfl,?_⟩
  unfold upper
  change 2*(d:ℝ)*p.L+1+p.L*((p.k:ℝ)+2*p.r)*128^j / (d:ℝ)^(1/4:ℝ) ≤ _
  rw [← hdx₂]
  linarith

theorem parseval_rate (G : ℕ → ℝ) (n : ℕ) (hn : n = 1 ∨ n = 2)
    (lo : ∀ᶠ d : ℕ in atTop, 2*(d:ℝ)-1 ≤ G d)
    (hi : ∀ p : Plan, p.n = n → G p.d ≤ upper p) :
    (fun d => G d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ) / log d) := by
  refine IsBigO.of_bound (96*log 128 + 41) ?_
  have hx := (tendsto_rpow_atTop (show (0:ℝ)<1/8 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hx.eventually (eventually_ge_atTop 120),
    hl.eventually (eventually_ge_atTop (16*log 128)),lo] with d hd hlog low
  simp only [Function.comp_apply] at hd hlog
  obtain ⟨p,he,hf,hb⟩ := choose_plan d n hn hd hlog
  have h := hi p hf
  rw [he] at h
  have hp : 0 < log d := by linarith [log_base]
  have hd' : 0 < (d:ℝ) := by
    by_contra! h₀
    rw [le_antisymm h₀ (Nat.cast_nonneg d), log_zero] at hp
    exact lt_irrefl _ hp
  have hu : 1 ≤ (d:ℝ)/log d := (one_le_div hp).mpr (by linarith [log_le_sub_one_of_pos hd'])
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (d:ℝ) / log d),abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right log_base (zero_le_one.trans hu)]
  · linarith

theorem parseval_limit (G : ℕ → ℝ) (n : ℕ) (hn : n = 1 ∨ n = 2)
    (lo : ∀ᶠ d : ℕ in atTop, 2*(d:ℝ)-1 ≤ G d)
    (hi : ∀ p : Plan, p.n = n → G p.d ≤ upper p) :
    Tendsto (fun d => G d / (d:ℝ)) atTop (𝓝 2) := by
  have h := (parseval_rate G n hn lo hi).mul
    (isBigO_refl (fun d : ℕ => (d:ℝ)⁻¹) atTop)
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun d : ℕ => ((d:ℝ)/log d)*(d:ℝ)⁻¹) atTop (𝓝 0) := by
    apply (tendsto_const_nhds.div_atTop (a := (1:ℝ)) hl).congr'
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    simp only [Function.comp_apply,div_eq_mul_inv]
    rw [mul_right_comm (d:ℝ),mul_inv_cancel₀ hd'.ne']
  have z := (h.trans_tendsto ht).add (tendsto_const_nhds (x := (2:ℝ)))
  rw [zero_add] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  field_simp

end ProjectiveMomentLifting.HighOrder
