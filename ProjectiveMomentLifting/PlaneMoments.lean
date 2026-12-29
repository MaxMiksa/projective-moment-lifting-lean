import ProjectiveMomentLifting.HighOrder
import ProjectiveMomentLifting.Beta
import Mathlib.Data.Nat.Choose.Sum

/-! Inversion by adjacent beta shifts. The normalized mixed moments need no
linear independence assumption and no change of polynomial basis. -/

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory HighOrder Finset

def shift (p : Plan) (a : ℝ) (F : ℝ → ℝ) (c : ℝ) (k l : ℕ) : ℝ :=
  (∫ t, F t ∂Beta.law (a+k) (((p.d:ℝ)-1)*a+l)) - c

def mix (i : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (i+1), (i.choose k : ℝ) * g k (i-k)) / 2^i

variable (p : Plan) {a : ℝ} {F : ℝ → ℝ} {C : ℝ}

theorem adjacent (ha : 1/2 ≤ a) (hf : Measurable F)
    (hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, |F t| ≤ C) (c : ℝ) (k l : ℕ) :
    shift p a F c k (l+1) = shift p a F c k l +
      (a+k) / (((p.d:ℝ)-1)*a+l) * (shift p a F c k l - shift p a F c (k+1) l) := by
  have hd : (1:ℝ) < p.d := by exact_mod_cast (show 1 < p.d by nlinarith [p.order,p.threshold])
  have hp : 0 < a := by linarith
  have hx : 0 < a+k := by positivity
  have hy : 0 < ((p.d:ℝ)-1)*a+l := by have := sub_pos.mpr hd; positivity
  have ht := Beta.bounded_integrable hx hy hf hb
  have hm : Integrable (fun t => t * F t) (Beta.law (a+k) (((p.d:ℝ)-1)*a+l)) := by
    apply Beta.bounded_integrable hx hy (measurable_id'.mul hf) (C := C)
    intro t h
    rw [abs_mul,abs_of_pos h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2.le).trans (hb t h)
  unfold shift
  rw [Nat.cast_succ,Nat.cast_succ,← add_assoc a,← add_assoc _ (l:ℝ),
    Beta.tilt_right hx hy, Beta.tilt_left hx hy]
  simp_rw [sub_mul (1:ℝ) _ (F _),one_mul]
  rw [integral_sub ht hm]
  field_simp
  ring

theorem ratio (ha : 1/2 ≤ a) {k : ℕ} (hk : k < p.j) (l : ℕ) :
    0 ≤ (a+k) / (((p.d:ℝ)-1)*a+l) ∧
    (a+k) / (((p.d:ℝ)-1)*a+l) ≤ 1/(30*(p.j:ℝ)) := by
  have hj : (2:ℝ) ≤ p.j := by exact_mod_cast p.order
  have hd : 120*(p.j:ℝ)^2 ≤ p.d := by exact_mod_cast p.threshold
  have hk' : (k:ℝ)+1 ≤ p.j := by exact_mod_cast hk
  have hp : 0 < a := by linarith
  have hj' : (0:ℝ) < p.j := by linarith
  have hd' : (0:ℝ) < p.d-1 := by nlinarith
  refine ⟨by positivity,(div_le_div_iff₀ (by positivity) (by positivity)).2 ?_⟩
  have hs : a+k ≤ 2*p.j*a := by nlinarith
  have he : 60*(p.j:ℝ)^2 ≤ p.d-1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right he hp.le,
    mul_le_mul_of_nonneg_right hs hj'.le, Nat.cast_nonneg (α := ℝ) l]

/-- Uniform control of the deviation from the left shift. -/
theorem deviation (ha : 1/2 ≤ a) (hf : Measurable F)
    (hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, |F t| ≤ C) {c M : ℝ} (hM : 0 ≤ M)
    {i : ℕ} (hi : i ≤ p.j) (h : ∀ k ≤ i, |shift p a F c k 0| ≤ M)
    (k l : ℕ) (hkl : k+l ≤ i) :
    |shift p a F c k l - shift p a F c k 0| ≤ l * (M / (12*(p.j:ℝ))) := by
  have hj : (0:ℝ) < p.j := by exact_mod_cast (show 0 < p.j by have := p.order; omega)
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    have small (r : ℕ) (hr : r+l ≤ i) : |shift p a F c r l| ≤ 13/12*M := by
      have hl : (l:ℝ) ≤ p.j := by exact_mod_cast (show l ≤ p.j by omega)
      have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ M/(12*(p.j:ℝ)) by positivity)
      rw [show (p.j:ℝ)*(M/(12*p.j)) = M/12 by field_simp; ring] at hm
      have u := abs_sub_abs_le_abs_sub (shift p a F c r l) (shift p a F c r 0)
      linarith [ih r hr,h r (by omega)]
    obtain ⟨h₁,h₂⟩ := ratio p ha (k := k) (by omega) l
    rw [adjacent p ha hf hb,add_sub_right_comm,Nat.cast_succ,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add (ih k (by omega)) ?_)
    rw [abs_mul,abs_of_nonneg h₁]
    refine (mul_le_mul h₂ ((abs_sub _ _).trans
      (add_le_add (small k (by omega)) (small (k+1) (by omega))))
      (abs_nonneg _) (by positivity)).trans ?_
    rw [one_div, inv_mul_eq_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg hM hj.le]

theorem mixed_bound {g : ℕ → ℕ → ℝ} {i : ℕ} (hi : 2 ≤ i) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ k < i, |g k (i-k)| ≤ D) :
    |mix i g| ≤ D + |g i 0| / 4 := by
  have hs : (∑ k ∈ range (i+1), (i.choose k : ℝ)) = 2^i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [sum_range_succ,Nat.choose_self,Nat.cast_one] at hs
  have ht : (4:ℝ) ≤ 2^i := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hi)
  unfold mix
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^i),sum_range_succ,Nat.choose_self,
    Nat.cast_one,one_mul,Nat.sub_self]
  apply (div_le_iff₀ (by positivity)).2
  have hu : |∑ k ∈ range i, (i.choose k : ℝ) * g k (i-k)| ≤
      (∑ k ∈ range i, (i.choose k : ℝ)) * D := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) (by positivity)
  refine (abs_add_le _ _).trans ?_
  nlinarith [congrArg (fun x => x * D) hs,
    mul_le_mul_of_nonneg_right ht (abs_nonneg (g i 0))]

theorem shifted_bound (ha : 1/2 ≤ a) (hf : Measurable F)
    (hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, |F t| ≤ C) {c M : ℝ} (hM : 0 ≤ M)
    {i : ℕ} (hi : i ≤ p.j) (h : ∀ k ≤ i, |shift p a F c k 0| ≤ M)
    (k l : ℕ) (hkl : k+l ≤ i) :
    |shift p a F c k l| ≤ |shift p a F c k 0| + M/12 := by
  have hj : (0:ℝ) < p.j := by exact_mod_cast (show 0 < p.j by have := p.order; omega)
  have hl : (l:ℝ) ≤ p.j := by exact_mod_cast (show l ≤ p.j by omega)
  have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ M/(12*(p.j:ℝ)) by positivity)
  rw [show (p.j:ℝ)*(M/(12*p.j)) = M/12 by field_simp; ring] at hm
  linarith [deviation p ha hf hb hM hi h k l hkl,
    abs_sub_abs_le_abs_sub (shift p a F c k l) (shift p a F c k 0)]

theorem estimate (p : Plan) {a : ℝ} (ha : 1/2 ≤ a)
    {F : ℝ → ℝ} (hf : Measurable F) {C : ℝ} (hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, |F t| ≤ C)
    {c u : ℝ} (hu : 0 ≤ u)
    (h0 : shift p a F c 0 0 = 0) (h1 : shift p a F c 1 0 = 0)
    (h : ∀ i, 2 ≤ i → i ≤ p.j →
      |shift p a F c i 0 + shift p a F c 0 i - 2 * mix i (shift p a F c)| ≤
        25*(i:ℝ)*8^i*u) :
    |shift p a F c p.j 0| ≤ 128^p.j*u ∧ |shift p a F c 0 p.j| ≤ 2*(128^p.j*u) := by
  have all : ∀ i ≤ p.j, |shift p a F c i 0| ≤ 128^i*u := by
    apply inversion (b := fun i => shift p a F c i 0) hu h0 h1
    intro i hi hij M hM prev
    let g := shift p a F c
    change |g i 0| ≤ _
    by_cases he : |g i 0| ≤ M
    · linarith [show 0 ≤ 100*(i:ℝ)*8^i*u by positivity]
    have big : ∀ k ≤ i, |g k 0| ≤ |g i 0| := by
      intro k hk
      rcases hk.eq_or_lt with rfl|hlt
      · exact le_rfl
      exact (prev k hlt).trans (le_of_not_ge he)
    have low (k : ℕ) (hk : k < i) : |g k (i-k)| ≤ M + |g i 0|/12 :=
      (shifted_bound p ha hf hb (abs_nonneg _) hij big k (i-k) (by omega)).trans
        (add_le_add_right (prev k hk) _)
    have hm := mixed_bound hi (by positivity) low
    have hz := low 0 (by omega)
    rw [Nat.sub_zero] at hz
    have hh : |g i 0 + g 0 i - 2 * mix i g| ≤ 25*(i:ℝ)*8^i*u := h i hi hij
    rw [abs_le] at hh hz hm
    rcases le_total 0 (g i 0) with hp|hn
    · rw [abs_of_nonneg hp] at *
      linarith
    · rw [abs_of_nonpos hn] at *
      linarith
  refine ⟨all _ le_rfl, ?_⟩
  have ht : ∀ k ≤ p.j, |shift p a F c k 0| ≤ 128^p.j*u :=
    fun k hk => (all k hk).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hu)
  have hs := shifted_bound p ha hf hb (by positivity) le_rfl ht 0 p.j (by omega)
  rw [h0,abs_zero] at hs
  linarith [show 0 ≤ (128:ℝ)^p.j*u by positivity]

end ProjectiveMomentLifting.PlaneMoments
