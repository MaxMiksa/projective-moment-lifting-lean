import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace ProjectiveMomentLifting.Repeated
open MeasureTheory Set Real
open scoped Interval

def k : ℝ := 3 * √10

def coarse (d : ℝ) := 4*d^2/(d-1)^2 + 18*d/(d+1)
def realCost (d : ℝ) := 2*d*(d+1)/(d-1)^2 + 27*(d+1)/(2*(d+2))
def fine (d : ℝ) := 72*d/(d+1) + 64*d^2/(9*(d-1)^2)

variable {d : ℝ}

theorem coarse_bound (hd : 3 ≤ d) : 4 * coarse d ≤ 90 := by
  have h : 0 < d - 1 := by linarith
  have hp : 0 < d := by linarith
  have he : 45/2 - coarse d = (d-3)*(d^2+22*d-15)/(2*(d-1)^2*(d+1)) := by
    unfold coarse
    field_simp
    ring
  have h₁ : 0 ≤ d - 3 := by linarith
  have h₂ : 0 ≤ d^2+22*d-15 := by nlinarith
  have h₃ : 0 ≤ 45/2 - coarse d := by rw [he]; positivity
  linarith

theorem real_bound (hd : 3 ≤ d) : 4 * realCost d ≤ 78 := by
  have h : 0 < d - 1 := by linarith
  have hp : 0 < d := by linarith
  have h₁ : 2*d*(d+1)/(d-1)^2 ≤ 6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ d - 3 by linarith) (show 0 ≤ 4*d-2 by linarith)]
  have h₂ : 27*(d+1)/(2*(d+2)) ≤ 27/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold realCost
  linarith

theorem fine_bound (hd : 3 ≤ d) : fine d ≤ 712/9 := by
  have h : 0 < d - 1 := by linarith
  have hp : 0 < d := by linarith
  have he : 712/9 - fine d =
      8*(65*(d-3)^2+220*(d-3)+164)/(9*(d-1)^2*(d+1)) := by
    unfold fine
    field_simp
    ring
  have h₁ : 0 ≤ d - 3 := by linarith
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem reserve {r : ℝ} (hd : 3 ≤ d) (hr : r^2 ≤ 80) : r + 1/d < k := by
  have hi : 1/d ≤ (1:ℝ)/3 := one_div_le_one_div_of_le (by norm_num) hd
  have hu : r ≤ 9 := by nlinarith
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have hl : (28:ℝ)/9 < √10 := by nlinarith [Real.sqrt_nonneg 10]
  unfold k
  linarith

theorem legacy_constant : 2*k + 4 < 23 := by
  unfold k
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]

def cubic (t : ℝ) := (2*t-1)^3

theorem two_frame (t : ℝ) : cubic t + cubic (1-t) = 0 := by
  unfold cubic
  ring

theorem not_affine : ¬ ∃ a b : ℝ, ∀ t ∈ Icc (0:ℝ) 1, cubic t = a*t+b := by
  rintro ⟨a,b,h⟩
  have h₀ := h 0 (by constructor <;> norm_num)
  have h₁ := h 1 (by constructor <;> norm_num)
  have h₂ := h (1/4) (by constructor <;> norm_num)
  unfold cubic at *
  linarith


/-- Integrated difference between two translates of the same latitude test. -/
theorem segment {g : ℝ → ℝ} {a b l c C : ℝ} (hl : 0 ≤ l)
    (ha : IntervalIntegrable g volume a (a+l))
    (hb : IntervalIntegrable g volume b (b+l))
    (h : ∀ s ∈ Icc (0:ℝ) l, |c + g (a+s) - g (b+s)| ≤ C) :
    |l*c + (∫ s in a..a+l, g s) - (∫ s in b..b+l, g s)| ≤ C*l := by
  have ia : IntervalIntegrable (fun s => g (a+s)) volume 0 l := by
    simpa using ha.comp_add_left a
  have ib : IntervalIntegrable (fun s => g (b+s)) volume 0 l := by
    simpa using hb.comp_add_left b
  have ic : IntervalIntegrable (fun _ => c) volume 0 l := intervalIntegrable_const
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := l) (f := fun s => c + g (a+s) - g (b+s)) (C := C)
    (fun s hs => by
      rw [uIoc_of_le hl] at hs
      exact (Real.norm_eq_abs _).trans_le (h s (Ioc_subset_Icc_self hs)))
  rw [intervalIntegral.integral_sub (ic.add ia) ib,
    intervalIntegral.integral_add ic ia, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_add_left,
    Real.norm_eq_abs, sub_zero, abs_of_nonneg hl, add_zero, add_zero, smul_eq_mul] at hh
  exact hh

theorem circle {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    {t c C D : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h₀ : ∀ s ∈ Icc (0:ℝ) (1-t), |c + g s - g (t+s)| ≤ C)
    (h₁ : ∀ s ∈ Icc (0:ℝ) t, |c + g (1-t+s) - g s| ≤ D) :
    |c| ≤ C*(1-t) + D*t := by
  have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have left (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : IntervalIntegrable g volume 0 u := by
    apply hg.mono_set
    rw [uIcc_of_le hu.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hu.2
  have right (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : IntervalIntegrable g volume u 1 := by
    apply hg.mono_set
    rw [uIcc_of_le hu.2, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hu.1 le_rfl
  have h := segment (a := 0) (b := t) (g := g) (c := c) (C := C) ht'.1
    (by simpa using left _ ht') (by simpa using right _ ht) (by simpa using h₀)
  have h' := segment (a := 1-t) (b := 0) (g := g) (c := c) (C := D) ht.1
    (by simpa using right _ ht') (by simpa using left _ ht) (by simpa using h₁)
  simp only [zero_add, add_sub_cancel, sub_add_cancel] at h h'
  have e := intervalIntegral.integral_add_adjacent_intervals (left _ ht) (right _ ht)
  have e' := intervalIntegral.integral_add_adjacent_intervals (left _ ht') (right _ ht')
  have a := abs_le.mp h
  have b := abs_le.mp h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-- Scalar evaluation against a centered basis test of radius e.
A is the value on the axial basis and g is the affine residual. -/
structure Tests (g : ℝ → ℝ) (A e : ℝ) (d : ℕ) : Prop where
  integrable : IntervalIntegrable g volume 0 1
  axis : |A| ≤ e
  pair : ∀ t ∈ Icc (0:ℝ) 1, |A + g t + g (1-t)| ≤ e
  triple : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t+s ≤ 1 →
    |A + g t + g s + g (1-t-s)| ≤ e
  many : ∀ j : ℕ, j < d → ∀ t : ℝ, 0 ≤ t → j*t ≤ 1 →
    |A + j*g t + g (1-j*t)| ≤ e

variable {g : ℝ → ℝ} {A e : ℝ} {n : ℕ}

theorem unwrapped (h : Tests g A e n) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hu : t+s ≤ 1) :
    |g t + g s - g (t+s)| ≤ 2*e := by
  have a := abs_le.mp (h.triple t s ht hs hu)
  have b := abs_le.mp (h.pair (t+s) ⟨add_nonneg ht hs, hu⟩)
  rw [← sub_sub] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem wrapped (h : Tests g A e n) {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) t) :
    |A + g t + g (1-t+s) - g s| ≤ 3*e := by
  have a := abs_le.mp (h.pair t ht)
  have b := abs_le.mp (h.pair (1-t+s) ⟨by linarith [ht.2, hs.1], by linarith [hs.2]⟩)
  have c := abs_le.mp (h.triple (1-t) (1-(1-t+s)) (by linarith [ht.2])
    (by linarith [hs.2]) (by linarith [hs.1]))
  rw [show 1-(1-t)-(1-(1-t+s)) = s by ring] at c
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem basic_bound (h : Tests g A e n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |g t| ≤ 2*(1+t)*e := by
  have hh := circle h.integrable (c := g t) (C := 2*e) (D := 4*e) ht
    (fun s hs => unwrapped h ht.1 hs.1 (by linarith [hs.2]))
    (fun s hs => by
      have a := abs_le.mp (wrapped h ht hs)
      have b := abs_le.mp h.axis
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith

/-- In the wrapped branch the axial term cancels before estimating. -/
theorem repeated_bound (h : Tests g A e n) {t : ℝ} {j : ℕ}
    (hj : j < n) (ht : 0 ≤ t) (hu : j*t ≤ 1) : j * |g t| ≤ 4*e := by
  have hv : 1-j*t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu, sub_le_self _ (by positivity)⟩
  have b := abs_le.mp (h.many j hj t ht hu)
  have hh := circle h.integrable (c := -(j*g t)) (C := 4*e) (D := 4*e) hv
    (fun s hs => by
      have a := abs_le.mp (unwrapped h hv.1 hs.1 (by linarith [hs.2]))
      have z := abs_le.mp h.axis
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun s hs => by
      have a := abs_le.mp (wrapped h hv hs)
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)] at hh
  linarith

theorem envelope (h : Tests g A e n) (hn : 3 ≤ n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |g t| ≤ max (4/((n:ℝ)-1)) (6*t) * e := by
  have he := (abs_nonneg A).trans h.axis
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  by_cases big : 1/2 ≤ t
  · refine (basic_bound h ht).trans (mul_le_mul_of_nonneg_right ?_ he)
    exact le_max_of_le_right (by linarith)
  by_cases cap : ((n:ℝ)-1)*t ≤ 1
  · have hcast : ((n-1 : ℕ) : ℝ) = n-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hh := repeated_bound h (j := n-1) (by omega) ht.1 (by rwa [hcast])
    rw [hcast] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
    exact hh
  have ht0 : 0 < t := lt_of_not_ge fun hle =>
    cap ((mul_nonpos_of_nonneg_of_nonpos hp.le hle).trans zero_le_one)
  let j := ⌊1/t⌋₊
  have hj : (j:ℝ)*t ≤ 1 := (le_div_iff₀ ht0).mp (Nat.floor_le (by positivity))
  have hj' : 1 < ((j:ℝ)+1)*t := (div_lt_iff₀ ht0).mp (Nat.lt_floor_add_one _)
  have hlo : 2 ≤ j := Nat.le_floor (by rw [le_div_iff₀ ht0]; norm_num; linarith)
  have hlt : (j:ℝ) < (n:ℝ)-1 := lt_of_mul_lt_mul_right (hj.trans_lt (not_le.mp cap)) ht0.le
  have hjn : j < n := by exact_mod_cast (show (j:ℝ) < n by linarith)
  have hb := repeated_bound h hjn ht.1 hj
  have hl : (2:ℝ) ≤ j := by exact_mod_cast hlo
  have hc : 4 ≤ (j:ℝ)*(6*t) := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by linarith)
  rw [← mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_right hc he)


theorem not_quadratic : ¬ ∃ a b c : ℝ, ∀ x y : ℝ, x^2+y^2 = 1 →
    cubic (x^2) = a*x^2 + b*x*y + c*y^2 := by
  rintro ⟨a,b,c,h⟩
  have ha := h 1 0 (by norm_num)
  have hc := h 0 1 (by norm_num)
  norm_num [cubic] at ha hc
  have hs : (√3/2)^2 = 3/4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h₁ := h (1/2) (√3/2) (by rw [hs]; norm_num)
  have h₂ := h (-(1/2)) (√3/2) (by rw [hs]; norm_num)
  rw [hs] at h₁ h₂
  unfold cubic at h₁ h₂
  linarith

theorem correction (a : ℝ) :
    (∫ t in (0:ℝ)..a/6, a^2 - 36*t^2) = a^3/9 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (((continuous_pow 2).intervalIntegrable _ _).const_mul 36), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  norm_num
  ring

theorem complex_cost (hd : 3 ≤ d) :
    d^2 * (36*(2/(d*(d+1))) + (d-1) *
      (∫ t in (0:ℝ)..(4/(d-1))/6, (4/(d-1))^2 - 36*t^2)) = fine d := by
  have hp : 0 < d := by linarith
  have hm : 0 < d-1 := by linarith
  rw [correction]
  unfold fine
  field_simp
  ring

theorem real_cost (hd : 3 ≤ d) :
    d*(d+1)/2 * ((4/(d-1))^2 + 36*(3/(d*(d+2)))) = 4*realCost d := by
  have hp : 0 < d := by linarith
  have hm : 0 < d-1 := by linarith
  unfold realCost
  field_simp
  ring

theorem complex_coarse_cost (hd : 3 ≤ d) :
    d^2 * ((4/(d-1))^2 + 36*(2/(d*(d+1)))) = 4*coarse d := by
  have hp : 0 < d := by linarith
  have hm : 0 < d-1 := by linarith
  unfold coarse
  field_simp
  ring

theorem density_correction {a M : ℝ} {w : ℝ → ℝ}
    (ha : 0 ≤ a) (hu : a/6 ≤ 1)
    (hw : ∀ t ∈ Icc (0:ℝ) (a/6), w t ≤ M)
    (hi : IntervalIntegrable (fun t => w t * (max a (6*t)^2 - 36*t^2)) volume 0 1) :
    (∫ t in (0:ℝ)..1, w t * (max a (6*t)^2 - 36*t^2)) ≤ M * (a^3/9) := by
  let F := fun t => w t * (max a (6*t)^2 - 36*t^2)
  have hp : 0 ≤ a/6 := by positivity
  have hl : IntervalIntegrable F volume 0 (a/6) := by
    apply hi.mono_set
    rw [uIcc_of_le hp, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hu
  have hr : IntervalIntegrable F volume (a/6) 1 := by
    apply hi.mono_set
    rw [uIcc_of_le hu, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hp le_rfl
  have hz : (∫ t in (a/6)..1, F t) = 0 := by
    calc
      _ = ∫ _ in (a/6)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hu] at ht
        unfold F
        rw [max_eq_right (by linarith [ht.1] : a ≤ 6*t)]
        ring
      _ = 0 := by simp
  change (∫ t in (0:ℝ)..1, F t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, hz, add_zero,
    ← correction, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hp hl
    ((intervalIntegrable_const.sub (((continuous_pow 2).intervalIntegrable _ _).const_mul 36)).const_mul M)
  intro t ht
  have ht' : 6*t ≤ a := by linarith [ht.2]
  unfold F
  rw [max_eq_left ht']
  exact mul_le_mul_of_nonneg_right (hw t ht)
    (by nlinarith [ht.1, mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ a+6*t by linarith [ht.1])])


section Moments

variable {μ : Measure ℝ} {K L : ℝ → ℝ}

/-- Cancellation of both affine coordinates under the two kernel moments. -/
theorem residual_integral (a b : ℝ)
    (hL : Integrable (fun t => K t * L t) μ)
    (ht : Integrable (fun t => t * K t) μ) (hk : Integrable K μ)
    (h₀ : (∫ t, K t ∂μ) = 1) (h₁ : (∫ t, t * K t ∂μ) = 1) :
    -(∫ t, K t * (L t - t*a - (1-t)*b) ∂μ) = a - ∫ t, K t * L t ∂μ := by
  have he : (fun t => K t * (L t - t*a - (1-t)*b)) =
      (fun t => K t * L t - a * (t * K t) - b * (K t - t * K t)) := by
    funext t
    ring
  erw [he, integral_sub (hL.sub (ht.const_mul a)) ((hk.sub ht).const_mul b),
    integral_sub hL (ht.const_mul a), integral_const_mul, integral_const_mul,
    integral_sub hk ht, h₀, h₁]
  ring

theorem square_bound {N : ℝ} (hn : 0 < N)
    (hk : Integrable (fun t => K t ^ 2) μ)
    (hg : Integrable (fun t => g t ^ 2) μ)
    (hp : Integrable (fun t => K t * g t) μ)
    (hm : (∫ t, K t ^ 2 ∂μ) = N) :
    (∫ t, K t * g t ∂μ)^2 ≤ N * ∫ t, g t ^ 2 ∂μ := by
  let r := ∫ t, K t * g t ∂μ
  have h : 0 ≤ ∫ t, (N^2 * g t^2 - (2*N*r)*(K t*g t) + r^2 * K t^2) ∂μ := by
    apply integral_nonneg
    intro t
    simp only [Pi.zero_apply]
    nlinarith only [sq_nonneg (N*g t-r*K t)]
  erw [integral_add ((hg.const_mul (N^2)).sub (hp.const_mul (2*N*r))) (hk.const_mul (r^2)),
    integral_sub (hg.const_mul _) (hp.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hm] at h
  apply le_of_mul_le_mul_left _ hn
  dsimp [r] at h
  linarith


theorem integrated_envelope (h : Tests g A e n) (hn : 3 ≤ n)
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) {N : ℝ} (hN : 0 < N)
    (hk : Integrable (fun t => K t ^ 2) μ)
    (hg : Integrable (fun t => g t ^ 2) μ)
    (hp : Integrable (fun t => K t * g t) μ)
    (hm : (∫ t, K t ^ 2 ∂μ) = N)
    (hi : Integrable (fun t => max (4/((n:ℝ)-1)) (6*t) ^ 2) μ) :
    (∫ t, K t * g t ∂μ)^2 ≤
      N * (∫ t, max (4/((n:ℝ)-1)) (6*t) ^ 2 ∂μ) * e^2 := by
  refine (square_bound hN hk hg hp hm).trans ?_
  rw [mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ hN.le
  apply integral_mono_ae hg (hi.mul_const _)
  filter_upwards [hs] with t ht
  have hh := pow_le_pow_left₀ (abs_nonneg _) (envelope h hn ht) 2
  rw [sq_abs, mul_pow] at hh
  exact hh

end Moments


def residual (L : ℝ → ℝ) (t : ℝ) := L t - t * L 1 - (1-t) * L 0

theorem tests_of_latitudes {L : ℝ → ℝ} {b : ℝ}
    (hi : IntervalIntegrable (residual L) volume 0 1)
    (ha : |L 1 + ((n:ℝ)-1)*L 0 - b| ≤ e)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, |L t + L (1-t) + ((n:ℝ)-2)*L 0 - b| ≤ e)
    (ht : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t+s ≤ 1 →
      |L t + L s + L (1-t-s) + ((n:ℝ)-3)*L 0 - b| ≤ e)
    (hm : ∀ j : ℕ, j < n → ∀ t : ℝ, 0 ≤ t → j*t ≤ 1 →
      |j*L t + L (1-j*t) + ((n:ℝ)-j-1)*L 0 - b| ≤ e) :
    Tests (residual L) (L 1 + ((n:ℝ)-1)*L 0 - b) e n := by
  refine ⟨hi, ha, ?_, ?_, ?_⟩
  · intro t h
    unfold residual
    convert hp t h using 2
    ring
  · intro t s h₁ h₂ h₃
    unfold residual
    convert ht t s h₁ h₂ h₃ using 2
    ring
  · intro j hj t h₁ h₂
    unfold residual
    convert hm j hj t h₁ h₂ using 2
    ring

theorem coarse_second {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hi : Integrable (fun t => max a (6*t)^2) μ)
    (ht : Integrable (fun t => t^2) μ) :
    (∫ t, max a (6*t)^2 ∂μ) ≤ a^2 + 36 * ∫ t, t^2 ∂μ := by
  have hb : (fun t => max a (6*t)^2) ≤ (fun t => a^2 + 36*t^2) := by
    intro t
    dsimp only
    rcases le_total a (6*t) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  have hh := integral_mono hi ((integrable_const _).add (ht.const_mul 36)) hb
  erw [integral_add (integrable_const (a^2)) (ht.const_mul 36), integral_const_mul 36] at hh
  simpa [Measure.real] using hh

theorem fine_second {w : ℝ → ℝ} (hd : 3 ≤ d)
    (hw : ∀ t ∈ Icc (0:ℝ) ((4/(d-1))/6), w t ≤ d-1)
    (hi : IntervalIntegrable (fun t => w t * (max (4/(d-1)) (6*t)^2 - 36*t^2)) volume 0 1)
    (ht : IntervalIntegrable (fun t => w t * t^2) volume 0 1)
    (hm : (∫ t in (0:ℝ)..1, w t * t^2) = 2/(d*(d+1))) :
    d^2 * (∫ t in (0:ℝ)..1, w t * max (4/(d-1)) (6*t)^2) ≤ 712/9 := by
  have hp : 0 < d-1 := by linarith
  have hu : 4/(d-1)/6 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ hp]
    linarith
  have h := density_correction (by positivity) hu hw hi
  have he : (fun t => w t * max (4/(d-1)) (6*t)^2) =
      fun t => 36*(w t*t^2) + w t * (max (4/(d-1)) (6*t)^2 - 36*t^2) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_add (ht.const_mul 36) hi,
    intervalIntegral.integral_const_mul, hm]
  refine le_trans ?_ (fine_bound hd)
  rw [← complex_cost hd, correction]
  exact mul_le_mul_of_nonneg_left (add_le_add_left h _) (sq_nonneg _)


theorem projection_with_reserve {μ : Measure ℝ} {L K : ℝ → ℝ}
    (h : Tests (residual L) A e n) (hn : 3 ≤ n)
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) {N : ℝ} (hN : 0 < N)
    (hk : Integrable (fun t => K t ^ 2) μ)
    (hg : Integrable (fun t => residual L t ^ 2) μ)
    (hp : Integrable (fun t => K t * residual L t) μ)
    (hm : (∫ t, K t ^ 2 ∂μ) = N)
    (hi : Integrable (fun t => max (4/((n:ℝ)-1)) (6*t) ^ 2) μ)
    (hc : N * (∫ t, max (4/((n:ℝ)-1)) (6*t) ^ 2 ∂μ) ≤ 80)
    (hL : Integrable (fun t => K t * L t) μ)
    (ht : Integrable (fun t => t * K t) μ) (hK : Integrable K μ)
    (h₀ : (∫ t, K t ∂μ) = 1) (h₁ : (∫ t, t * K t ∂μ) = 1) :
    |L 1 - ∫ t, K t * L t ∂μ| + e/n ≤ k*e := by
  have hh := (integrated_envelope h hn hs hN hk hg hp hm hi).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg e))
  have he := (abs_nonneg A).trans h.axis
  have hd : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hr := (reserve hd (Real.sq_sqrt (show (0:ℝ) ≤ 80 by norm_num)).le).le
  rw [← residual_integral (L 1) (L 0) hL ht hK h₀ h₁, abs_neg]
  change |∫ t, K t * residual L t ∂μ| + e/n ≤ k*e
  have hb : |∫ t, K t * residual L t ∂μ| ≤ √80 * e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
    exact hh
  have hz := mul_le_mul_of_nonneg_right hr he
  rw [add_mul, one_div, inv_mul_eq_div] at hz
  exact (add_le_add_right hb _).trans hz

end ProjectiveMomentLifting.Repeated
