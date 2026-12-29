import ProjectiveMomentLifting.Beta
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-! Continuous two- and three-slot laws and signed block arithmetic. -/
noncomputable section
namespace ProjectiveMomentLifting.Blocks
open MeasureTheory Set Real

def F (t : ℝ) := 105 / 4 * (√t - (√t)^3)
def D (t : ℝ) := F t - F (1-t)
def Q (a b c : ℝ) := D a + D b + D c
def primitive (t : ℝ) := 35 / 2 * (√t)^3 - 21 / 2 * (√t)^5
def G (t : ℝ) := primitive t + primitive (1-t) - 7
def loss (t : ℝ) := 35 / 4 * (√t)^3 + 21 / 4 * (√t)^5
def R (t : ℝ) := 14 - loss t - loss (1-t)

theorem F_eq {t : ℝ} (ht : 0 ≤ t) : F t = 105/4 * √t * (1-t) := by
  unfold F
  linear_combination -105/4 * √t * Real.sq_sqrt ht

theorem D_flip (x : ℝ) : D (1-x) = -D x := by
  simp [D, sub_sub_cancel, neg_sub]

theorem D_factor {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    D t = 105/4 * √t * √(1-t) * (√(1-t) - √t) := by
  rw [D, F_eq h.1, F_eq (sub_nonneg.mpr h.2), sub_sub_cancel]
  linear_combination 105/4 * √(1-t) * Real.sq_sqrt h.1 -
    105/4 * √t * Real.sq_sqrt (sub_nonneg.mpr h.2)

theorem D_nonneg {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/2) : 0 ≤ D t := by
  rw [D_factor ⟨ht, by linarith⟩]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (sqrt_le_sqrt (by linarith)))

private theorem slope {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1/2) :
    x * D y ≤ y * D x := by
  have hu := sqrt_le_sqrt h
  have hv := sqrt_le_sqrt (show 1-y ≤ 1-x by linarith)
  have hw := sqrt_le_sqrt (show y ≤ 1-y by linarith)
  have e := mul_le_mul (mul_le_mul hu hv (sqrt_nonneg _) (sqrt_nonneg _))
    (sub_le_sub hv hu) (sub_nonneg.mpr hw) (by positivity)
  rw [D_factor ⟨hx.trans h, by linarith⟩, D_factor ⟨hx, by linarith⟩]
  calc
    _ = 105/4 * √x * √y * (√x * √(1-y) * (√(1-y) - √y)) := by
      linear_combination -105/4 * √y * √(1-y) * (√(1-y) - √y) * Real.sq_sqrt hx
    _ ≤ 105/4 * √x * √y * (√y * √(1-x) * (√(1-x) - √x)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by
      linear_combination 105/4 * √x * √(1-x) * (√(1-x) - √x) * Real.sq_sqrt (hx.trans h)

theorem subadditive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1/2) :
    D (a+b) ≤ D a + D b := by
  rcases (add_nonneg ha hb).eq_or_lt with e | e
  · rw [← e]
    simpa [D, F] using add_nonneg (D_nonneg ha (by linarith)) (D_nonneg hb (by linarith))
  apply le_of_mul_le_mul_left _ e
  linarith [slope ha (le_add_of_nonneg_right hb) h, slope hb (le_add_of_nonneg_left ha) h]

private theorem large {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b+c = 1)
    (hc : 1/2 ≤ c) : 0 ≤ D a + D b + D c := by
  have e := subadditive ha hb (by linarith)
  rw [show a+b = 1-c by linarith, D_flip] at e
  linarith

theorem Q_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c = 1) : 0 ≤ Q a b c := by
  unfold Q
  rcases le_total (1/2) a with h | h
  · linarith [large hb hc (by linarith) h]
  rcases le_total (1/2) b with k | k
  · linarith [large ha hc (by linarith) k]
  rcases le_total (1/2) c with l | l
  · exact large ha hb hs l
  exact add_nonneg (add_nonneg (D_nonneg ha h) (D_nonneg hb k)) (D_nonneg hc l)

theorem R_flip (t : ℝ) : R (1-t) = R t := by
  rw [R, R, sub_sub_cancel]
  ring

private theorem loss_bound {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : loss t ≤ 14*t := by
  have e := Real.sqrt_le_one.mpr h.2
  have k : (√t)^3 ≤ t := by
    rw [pow_succ, Real.sq_sqrt h.1]
    exact mul_le_of_le_one_right h.1 e
  unfold loss
  have j : (√t)^5 ≤ (√t)^3 := by
    rw [show 5 = 3+2 by decide, pow_add, Real.sq_sqrt h.1]
    exact mul_le_of_le_one_right (by positivity) h.2
  linarith

theorem R_nonneg {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : 0 ≤ R t := by
  unfold R
  linarith [loss_bound h, loss_bound (t := 1-t) ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩]

theorem F_cont : Continuous F := by unfold F; fun_prop
theorem D_cont : Continuous D := by unfold D F; fun_prop
theorem R_cont : Continuous R := by unfold R loss; fun_prop

private theorem power_integral (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..t, (√x)^n) = (√t)^(n+2) / (n/2 + 1 : ℝ) := by
  have eq : ∀ x : ℝ, 0 ≤ x → (√x)^n = x^((1:ℝ)/2*n) := fun x h => by
    rw [Real.sqrt_eq_rpow, Real.rpow_mul_natCast h]
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => x^((1:ℝ)/2*n))
    (by intro x hx; rw [uIcc_of_le ht] at hx; exact eq x hx.1),
    integral_rpow (Or.inl (by have := Nat.cast_nonneg (α := ℝ) n; linarith)),
    Real.zero_rpow (by positivity), sub_zero, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast ht]
  push_cast
  ring_nf

theorem F_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..t, F x) = primitive t := by
  unfold F primitive
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Real.continuous_sqrt.intervalIntegrable _ _) ((Real.continuous_sqrt.pow 3).intervalIntegrable _ _),
    power_integral 3 ht, show (∫ x in (0:ℝ)..t, √x) = (√t)^3 / (1/2+1) by
      simpa using power_integral 1 ht]
  norm_num
  ring

theorem D_integral {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..t, D x) = G t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (F_cont.intervalIntegrable (μ := volume) 0 (1-t)) (F_cont.intervalIntegrable (1-t) 1)
  rw [F_integral (sub_nonneg.mpr ht.2), F_integral zero_le_one,
    show primitive 1 = 7 by norm_num [primitive]] at h
  unfold D G
  rw [intervalIntegral.integral_sub (F_cont.intervalIntegrable _ _)
    ((show Continuous (fun x => F (1-x)) by unfold F; fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left F, sub_zero, F_integral ht.1]
  linarith


theorem R_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    R t = F t - (1-t)*D t - 2*G t := by
  unfold R loss G primitive D F
  linear_combination 105/4 * (√t - (√t)^3) * Real.sq_sqrt ht.1 +
    105/4 * (√(1-t) - (√(1-t))^3) * Real.sq_sqrt (sub_nonneg.mpr ht.2)

theorem triple_count {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ b in (0:ℝ)..1-t, Q t b (1-t-b)) = F t - R t := by
  have h : Continuous (fun b => D (1-t-b)) := by unfold D F; fun_prop
  have hg : G (1-t) = G t := by simp [G, add_comm]
  unfold Q
  rw [intervalIntegral.integral_add ((continuous_const.add D_cont).intervalIntegrable _ _)
    (h.intervalIntegrable _ _), intervalIntegral.integral_add (intervalIntegrable_const)
    (D_cont.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_comp_sub_left D, sub_self, sub_zero,
    D_integral ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, hg, R_eq ht]
  ring

theorem pair_mass : (∫ t in (0:ℝ)..1, R t / 4) = 1 := by
  have h : Continuous loss := by unfold loss; fun_prop
  have k : Continuous (fun x => loss (1-x)) := by unfold loss; fun_prop
  have e : (∫ t in (0:ℝ)..1, loss t) = 5 := by
    unfold loss
    rw [intervalIntegral.integral_add ((continuous_const.mul (Real.continuous_sqrt.pow 3)).intervalIntegrable _ _)
      ((continuous_const.mul (Real.continuous_sqrt.pow 5)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      power_integral 3 zero_le_one, power_integral 5 zero_le_one]
    norm_num
  unfold R
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((continuous_const.sub h).intervalIntegrable _ _) (k.intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (h.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_comp_sub_left loss,
    sub_self, sub_zero, e]
  norm_num

theorem triple_mass :
    (∫ t in (0:ℝ)..1, ∫ b in (0:ℝ)..1-t, Q t b (1-t-b) / 3) = 1 := by
  have h := pair_mass
  rw [intervalIntegral.integral_div] at h
  rw [intervalIntegral.integral_congr (g := fun t => (F t - R t) / 3) (by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [intervalIntegral.integral_div, triple_count ht]),
    intervalIntegral.integral_div, intervalIntegral.integral_sub
      (F_cont.intervalIntegrable _ _) (R_cont.intervalIntegrable _ _), F_integral zero_le_one,
    show primitive 1 = 7 by norm_num [primitive]]
  linarith

theorem mixture_count {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    R t / 4 + R (1-t) / 4 + (1/2) * (∫ b in (0:ℝ)..1-t, Q t b (1-t-b)) = F t / 2 := by
  rw [R_flip, triple_count ht]
  ring

theorem beta_normalization : Beta.Z (1/2) 2 = 4/3 := by
  have hw : Beta.weight (1/2) 1 = fun x => x ^ (-(1/2):ℝ) := by
    funext x
    rw [Beta.weight, show (1/2:ℝ)-1 = -(1/2) by ring, sub_self, rpow_zero, mul_one]
  have e : Beta.Z (1/2) 1 = 2 := by
    rw [Beta.Z, hw, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2)))]
    norm_num [zero_rpow]
  have h := Beta.partition (a := 1/2) (b := 1) (by norm_num) (by norm_num)
  have k := Beta.recurrence (a := 1/2) (b := 1) (by norm_num) (by norm_num)
  norm_num only [one_add_one_eq_two] at h k
  linarith

theorem five_density {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    F t / 2 = (Beta.K 5 (1/2) t + 5/2) * Beta.weight (1/2) 2 t / Beta.Z (1/2) 2 := by
  have e := Beta.shift_left (1/2) 2 ht
  rw [Beta.weight, add_sub_cancel_right, show (2:ℝ)-1=1 by norm_num, Real.rpow_one,
    ← Real.sqrt_eq_rpow] at e
  rw [beta_normalization, F_eq ht.1.le, Beta.K]
  linear_combination 105/8 * e

theorem five_kernel (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, F t / 2 * f t) =
      ∫ t, (Beta.K 5 (1/2) t + 5/2) * f t ∂Beta.base 5 (1/2) := by
  rw [Beta.base, show ((5:ℝ)-1)*(1/2) = 2 by norm_num,
    Beta.integral_law (by norm_num) (by norm_num), ← integral_div,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [five_density ht]
  ring


/-- One step of degree elevation for arbitrary bounded measurable tests. -/
def average (f : ℝ → ℝ) (a b : ℝ) := ∫ t, f t ∂Beta.law a b

theorem elevate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hc : ∀ t ∈ Ioo (0:ℝ) 1, |f t| ≤ C) :
    (a+b) * average f a b = a * average f (a+1) b + b * average f a (b+1) := by
  have ht : Integrable (fun t => t * f t) (Beta.law a b) := by
    apply Beta.bounded_integrable ha hb (measurable_id.mul hm) (C := C)
    intro t h
    rw [abs_mul, id_eq, abs_of_pos h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2.le).trans (hc t h)
  have e : (∫ t, (1-t)*f t ∂Beta.law a b) = average f a b - ∫ t, t*f t ∂Beta.law a b := by
    simp_rw [sub_mul, one_mul]
    exact integral_sub (Beta.bounded_integrable ha hb hm hc) ht
  unfold average at *
  rw [Beta.tilt_left ha hb, Beta.tilt_right ha hb, e]
  field_simp
  ring

def signedCount (d z x y w : ℝ) := -(d-2+z)/2*x + (d-2+z)*y + (2-z/2)*w

theorem complex_density {d : ℝ} (hd : 4 ≤ d) (t : ℝ) :
    signedCount d (2/(d+1)) ((d+1)/(d-1)*(1-t)^2)
      (d*(d+1)/(d-1)*t*(1-t)) (d*(d+1)/2*t^2) = Beta.K d 1 t + d/2 := by
  have h : 0 < d-1 := by linarith
  have k : 0 < d+1 := by linarith
  unfold signedCount Beta.K
  field_simp
  ring

private theorem combine {d A B C U V P T : ℝ} (k : 0 < d+1)
    (h1 : (1+(d-1))*P = 1*U+(d-1)*V)
    (h2 : (1+d)*V = 1*B+d*A)
    (h3 : (2+(d-1))*U = 2*C+(d-1)*B)
    (e : U = d*T) :
    signedCount d (2/(d+1)) A B C = d*(d+1)*T-d/2*P := by
  unfold signedCount
  apply mul_left_cancel₀ (show 2*(d+1) ≠ 0 by positivity)
  calc
    _ = -d*(d-1)*A + 2*d*(d-1)*B + (4*d+2)*C := by field_simp; ring
    _ = _ := by linear_combination (d+1)*h1 + (d-1)*h2 - (2*d+1)*h3 + 2*(d+1)^2*e

theorem complex_kernel {d : ℝ} (hd : 4 ≤ d) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hc : ∀ t ∈ Ioo (0:ℝ) 1, |f t| ≤ C) :
    signedCount d (2/(d+1)) (average f 1 (d+1)) (average f 2 d) (average f 3 (d-1)) =
      ∫ t, (Beta.K d 1 t + d/2) * f t ∂Beta.base d 1 := by
  have h : 0 < d-1 := by linarith
  have k : 0 < d+1 := by linarith
  have h1 := elevate zero_lt_one h hm hc
  have h2 := elevate zero_lt_one (show 0 < d by linarith) hm hc
  have h3 := elevate (show (0:ℝ) < 2 by norm_num) h hm hc
  norm_num only [sub_add_cancel, one_add_one_eq_two, show (2:ℝ)+1=3 by norm_num] at h1 h2 h3
  have ht : Integrable (fun t => t*f t) (Beta.law 1 (d-1)) := by
    apply Beta.bounded_integrable zero_lt_one h (measurable_id.mul hm) (C := C)
    intro t ht
    rw [abs_mul, id_eq, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans (hc t ht)
  have e : average f 2 (d-1) = d * ∫ t, t*f t ∂Beta.law 1 (d-1) := by
    have hh := Beta.tilt_left zero_lt_one h f
    rw [one_add_one_eq_two, show 1+(d-1) = d by ring, div_one] at hh
    exact hh
  rw [Beta.base, mul_one, show (fun t => (Beta.K d 1 t + d/2) * f t) =
    fun t => d*(d+1)*(t*f t) - d/2*f t by funext t; unfold Beta.K; ring,
    integral_sub (ht.const_mul _) ((Beta.bounded_integrable zero_lt_one h hm hc).const_mul _),
    integral_const_mul, integral_const_mul]
  change _ = _ - _ * average f 1 (d-1)
  exact combine k h1 h2 h3 e


theorem decompose (d : ℕ) (hd : 4 ≤ d) :
    ∃ D r : ℕ, 4 ≤ D ∧ D ≤ 13 ∧ d = D + 10*r := by
  exact ⟨4+(d-4)%10, (d-4)/10, by omega, by omega, by omega⟩

theorem interpolation {d a : ℝ} (ha : 4 ≤ a) (hd : a ≤ d) (x y w : ℝ) :
    let p := (a+1)/(d+1)
    p ∈ Icc (0:ℝ) 1 ∧ signedCount a (2/(d+1)) x y w =
      (1-p)*signedCount a 0 x y w + p*signedCount a (2/(a+1)) x y w := by
  have hu : 0 < a+1 := by linarith
  have hv : 0 < d+1 := by linarith
  refine ⟨⟨div_nonneg hu.le hv.le, (div_le_one hv).mpr (by linarith)⟩, ?_⟩
  unfold signedCount
  field_simp
  ring

theorem concatenate (a r z x y w : ℝ) :
    signedCount a z x y w + r * (-5*x + 10*y) = signedCount (a+10*r) z x y w := by
  unfold signedCount
  ring

theorem counts (d z : ℝ) :
    signedCount d z 1 1 1 = 1+d/2 ∧
    d*(3/2) - signedCount d z 1 1 1 = d-1 ∧
    signedCount d z 1 2 3 = (d+2)*(3/2) := by
  unfold signedCount
  constructor
  · ring
  constructor <;> ring

theorem correction (f : ℕ → ℝ) (b s : ℕ) (e : ℝ) :
    e*(f b + f (s-b)) - e*(f 1 + f (b-1) + f (s-b)) =
      e*(f b - f (b-1) - f 1) := by ring

theorem common_padding {p q : ℝ} (hm : p-q = 3/2) (hq : q ≤ 5/36) :
    ∃ r : ℝ, 0 ≤ r ∧ p+r = 59/36 ∧ q+r = 5/36 ∧
      ∀ x y z : ℝ, (x+r*z)-(y+r*z) = x-y :=
  ⟨5/36-q, by linarith, by linarith, by ring, by intros; ring⟩

theorem synchronized {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (P N C : ℝ)
    (hp : |P| ≤ C) (hn : |N| ≤ C) :
    |59/36 * P - 5/36 * N| ≤ 16/9 * C ∧
    59/36 * (∑ i ∈ s, u i) - 5/36 * (∑ i ∈ s, v i) =
      ∑ i ∈ s, (59/36*u i - 5/36*v i) := by
  constructor
  · rw [abs_le] at hp hn ⊢
    constructor <;> linarith
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]

theorem seed_budget :
    (631389906121852961411 : ℝ) / 4592965237351562500000 < 5/36 := by norm_num


abbrev interval := volume.restrict (Ioo (0:ℝ) 1)

def triangle (p : ℝ × ℝ) :=
  if p.1+p.2 < 1 then Q p.1 p.2 (1-p.1-p.2) / 3 else 0

theorem triangle_integrable : Integrable triangle (interval.prod interval) := by
  let g := fun p : ℝ × ℝ => Q p.1 p.2 (1-p.1-p.2) / 3
  have hg : Continuous g := by unfold g Q D F; fun_prop
  have h : Integrable g (interval.prod interval) := by
    rw [interval, Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact h.indicator (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)

private theorem section_eq (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ b, f b * triangle (t,b) ∂interval) =
      ∫ b in (0:ℝ)..1-t, f b * (Q t b (1-t-b) / 3) := by
  have e : (fun b => f b * triangle (t,b)) =
      (Iio (1-t)).indicator (fun b => f b * (Q t b (1-t-b) / 3)) := by
    funext b
    simp only [triangle, Set.indicator, Set.mem_Iio, lt_sub_iff_add_lt, add_comm b t,
      mul_ite, mul_zero]
  rw [e, integral_indicator measurableSet_Iio, interval,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioo,
    min_eq_left (sub_le_self _ ht.1.le),
    intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2.le), integral_Ioc_eq_integral_Ioo]

theorem triple_test {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    (∫ p, (f p.1 + f p.2 + f (1-p.1-p.2)) * triangle p ∂interval.prod interval) =
      ∫ t in (0:ℝ)..1, f t * (F t - R t) := by
  have h : ∀ v : ℝ × ℝ → ℝ, Measurable v →
      Integrable (fun p => f (v p) * triangle p) (interval.prod interval) := by
    intro v hv
    exact triangle_integrable.bdd_mul (hm.comp hv).aestronglyMeasurable
      ⟨C, fun p => (Real.norm_eq_abs _).trans_le (hc _)⟩
  have h₁ := h Prod.fst measurable_fst
  have h₂ := h Prod.snd measurable_snd
  have h₃ := h (fun p => 1-p.1-p.2) (by fun_prop)
  have e₂ : (∫ p, f p.2 * triangle p ∂interval.prod interval) =
      ∫ p, f p.1 * triangle p ∂interval.prod interval := by
    rw [integral_prod_symm _ h₂, integral_prod _ h₁]
    congr 1
    funext t
    congr 1
    funext b
    simp [triangle, Q, add_comm b t, add_comm (D b) (D t), sub_right_comm (1:ℝ) b t]
  have e₃ : (∫ p, f (1-p.1-p.2) * triangle p ∂interval.prod interval) =
      ∫ p, f p.2 * triangle p ∂interval.prod interval := by
    rw [integral_prod _ h₃, integral_prod _ h₂]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [section_eq (fun b => f (1-t-b)) ht, section_eq f ht]
    have k := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1-t)
      (fun b => f b * (Q t b (1-t-b) / 3)) (1-t)
    rw [sub_self, sub_zero] at k
    rw [← k]
    simp only [sub_sub_cancel, Q, add_right_comm (D t)]
  dsimp only at h₃
  have h₁₂ : Integrable (fun p => f p.1 * triangle p + f p.2 * triangle p)
      (interval.prod interval) := h₁.add h₂
  simp_rw [add_mul]
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, e₃, e₂, integral_prod _ h₁,
    ← two_mul, show ∀ x : ℝ, 2*x+x = 3*x by intro; ring, ← integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [section_eq (fun _ => f t) ht, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, triple_count (Ioo_subset_Icc_self ht)]
  ring

def pairValue (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, (f t + f (1-t)) * (R t / 4)

def tripleValue (f : ℝ → ℝ) :=
  ∫ p, (f p.1 + f p.2 + f (1-p.1-p.2)) * triangle p ∂interval.prod interval

private theorem bounded_product {f g : ℝ → ℝ} (hm : Measurable f)
    {C : ℝ} (hc : ∀ t, |f t| ≤ C) (hg : Continuous g) :
    IntervalIntegrable (fun t => f t * g t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h : Integrable g interval :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact h.bdd_mul hm.aestronglyMeasurable ⟨C, fun t => (Real.norm_eq_abs _).trans_le (hc t)⟩

theorem pair_test {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    pairValue f = ∫ t in (0:ℝ)..1, f t * (R t / 2) := by
  have hr : Continuous (fun t => R t / 4) := R_cont.div_const _
  have h := bounded_product hm hc hr
  have k := bounded_product (show Measurable (fun t => f (1-t)) by fun_prop)
    (fun t => hc (1-t)) hr
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => f t * (R t / 4)) 1
  simp only [R_flip, sub_self, sub_zero] at e
  unfold pairValue
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add h k, e, ← intervalIntegral.integral_add h h]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring

theorem five_marginal {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    (pairValue f + 3*f 0) + 1/2*(tripleValue f + 2*f 0) =
      4*f 0 + ∫ t, (Beta.K 5 (1/2) t + 5/2) * f t ∂Beta.base 5 (1/2) := by
  have h := bounded_product hm hc (R_cont.div_const 2)
  have k := bounded_product hm hc (F_cont.sub R_cont)
  have e : pairValue f + 1/2 * tripleValue f = ∫ t in (0:ℝ)..1, F t / 2 * f t := by
    rw [pair_test hm hc, tripleValue, triple_test hm hc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h (k.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  rw [← five_kernel]
  linarith

theorem triangle_mass : (∫ p, triangle p ∂interval.prod interval) = 1 := by
  rw [integral_prod _ triangle_integrable, ← triple_mass,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [one_mul] using section_eq (fun _ => 1) ht

theorem triangle_nonneg {p : ℝ × ℝ} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    0 ≤ triangle p := by
  unfold triangle
  split
  · exact div_nonneg (Q_nonneg hx hy (by linarith) (by ring)) (by norm_num)
  exact le_rfl

theorem real_kernel {d : ℝ} (hd : 4 ≤ d) (f : ℝ → ℝ) :
    (d+2)/2 * average f (3/2) ((d-1)/2) =
      ∫ t, (Beta.K d (1/2) t + d/2) * f t ∂Beta.base d (1/2) := by
  have h := Beta.tilt_left (show (0:ℝ) < 1/2 by norm_num)
    (show 0 < (d-1)/2 by linarith) f
  rw [show (1:ℝ)/2+1=3/2 by norm_num] at h
  rw [average, h, Beta.base, show (d-1)*(1/2) = (d-1)/2 by ring,
    show (fun t => (Beta.K d (1/2) t + d/2) * f t) =
      fun t => (d*(d+2)/2)*(t*f t) by funext t; unfold Beta.K; ring,
    integral_const_mul]
  ring


section Scaling
variable {a b c : ℝ}

def simplexWeight (a b c : ℝ) (p : ℝ × ℝ) :=
  if p.1+p.2 < 1 then p.1^(a-1)*p.2^(b-1)*(1-p.1-p.2)^(c-1) else 0

theorem simplex_flip (a b c x y : ℝ) :
    simplexWeight a b c (x,y) = simplexWeight b a c (y,x) := by
  simp only [simplexWeight, add_comm x y, sub_right_comm (1:ℝ) x y, mul_comm (x^(a-1)) (y^(b-1))]

private theorem scale_point (a b c : ℝ) {x t : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-x) * simplexWeight a b c (x,(1-x)*t) =
      Beta.weight a (b+c) x * Beta.weight b c t := by
  have hu := sub_pos.mpr hx.2
  have he : x+(1-x)*t < 1 := by nlinarith [mul_pos hu (sub_pos.mpr ht.2)]
  simp only [simplexWeight, if_pos he, Beta.weight]
  rw [show 1-x-(1-x)*t = (1-x)*(1-t) by ring, Real.mul_rpow hu.le ht.1.le,
    Real.mul_rpow hu.le (sub_nonneg.mpr ht.2.le),
    show b+c-1 = (b-1)+(c-1)+1 by ring, Real.rpow_add_one hu.ne', Real.rpow_add hu]
  ring

theorem scale_section (a b c : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (∫ y, simplexWeight a b c (x,y)*f y ∂interval) =
    Beta.weight a (b+c) x * ∫ t, Beta.weight b c t * f ((1-x)*t) ∂interval := by
  let g := fun y => simplexWeight a b c (x,y)*f y
  have e : g = (Iio (1-x)).indicator g := by
    funext y
    by_cases hy : y < 1-x
    · exact (indicator_of_mem (show y ∈ Iio (1-x) from hy) g).symm
    rw [indicator_of_not_mem (show y ∉ Iio (1-x) from hy)]
    simp [g,simplexWeight,show ¬x+y<1 by linarith]
  have hu := sub_pos.mpr hx.2
  have k := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) g hu.ne'
  rw [mul_zero,mul_one,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at k
  have ke : (∫ y in Ioo (0:ℝ) (1-x), g y) = (1-x) * ∫ t in Ioo (0:ℝ) 1, g ((1-x)*t) := by
    rw [k, mul_inv_cancel_left₀ hu.ne']
  change (∫ y, g y ∂interval) = _
  rw [e, integral_indicator measurableSet_Iio, interval, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioo, min_eq_left (sub_le_self _ hx.1.le), ke,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  dsimp only [g]
  rw [← mul_assoc,scale_point a b c hx ht,mul_assoc]

theorem simplex_section (a b c : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (∫ y, simplexWeight a b c (x,y) ∂interval) = Beta.weight a (b+c) x * Beta.Z b c := by
  simpa only [mul_one] using scale_section a b c (fun _ => 1) hx

theorem simplex_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Integrable (simplexWeight a b c) (interval.prod interval) := by
  have hm : Measurable (simplexWeight a b c) := by
    unfold simplexWeight
    exact Measurable.ite (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
      (((measurable_fst.pow_const _).mul (measurable_snd.pow_const _)).mul
        (((measurable_const.sub measurable_fst).sub measurable_snd).pow_const _)) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    by_contra hn
    have e := simplex_section a b c hx
    rw [integral_undef hn] at e
    exact (mul_pos (Beta.weight_pos _ _ hx) (Beta.Z_pos hb hc)).ne e
  · have hi : Integrable (Beta.weight a (b+c)) interval := Beta.integrable_weight ha (by positivity)
    refine (hi.mul_const (Beta.Z b c)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← simplex_section a b c hx]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    apply (abs_of_nonneg _).symm
    have hx' := hx.1
    have hy' := hy.1
    unfold simplexWeight
    dsimp only
    split
    · have : 0 ≤ 1-x-y := by linarith
      positivity
    exact le_rfl

theorem simplex_exchange (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hf : ∀ t, |f t| ≤ C) :
    (∫ x, Beta.weight a (b+c) x *
      (∫ t, Beta.weight b c t*f ((1-x)*t) ∂interval) ∂interval) =
    (∫ y, Beta.weight b (a+c) y*f y ∂interval)*Beta.Z a c := by
  have hi : Integrable (fun p => f p.2 * simplexWeight a b c p) (interval.prod interval) :=
    (simplex_integrable ha hb hc).bdd_mul (hm.comp measurable_snd).aestronglyMeasurable
      ⟨C,fun p => (Real.norm_eq_abs _).trans_le (hf _)⟩
  calc
    _ = ∫ x, ∫ y, f y * simplexWeight a b c (x,y) ∂interval ∂interval := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [← scale_section a b c f hx]
      simp_rw [mul_comm (f _)]
    _ = ∫ y, ∫ x, f y * simplexWeight a b c (x,y) ∂interval ∂interval :=
      integral_integral_swap hi
    _ = _ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simp_rw [simplex_flip a b c _ y]
      rw [integral_const_mul, simplex_section b a c hy]
      ring

theorem complement_product (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hf : ∀ t, |f t| ≤ C) :
    average (fun x => average (fun t => f ((1-x)*t)) b c) a (b+c) =
      average f b (a+c) := by
  have he := simplex_exchange ha hb hc hm hf
  have hz := simplex_exchange ha hb hc (measurable_const (a := (1:ℝ)))
    (C := 1) (fun _ => by norm_num)
  simp only [mul_one, integral_mul_const] at hz
  change Beta.Z a (b+c)*Beta.Z b c = Beta.Z b (a+c)*Beta.Z a c at hz
  simp only [average, Beta.integral_law ha (add_pos hb hc), Beta.integral_law hb hc,
    Beta.integral_law hb (add_pos ha hc), ← mul_div_assoc, integral_div]
  rw [← div_mul_eq_div_div, mul_comm (Beta.Z b c), hz, he]
  exact mul_div_mul_right _ _ (Beta.Z_pos ha hc).ne'

theorem complement (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    average (fun t => f (1-t)) a b = average f b a := by
  have k (g : ℝ → ℝ) : (∫ t, Beta.weight a b t*g (1-t) ∂interval) =
      ∫ t, Beta.weight b a t*g t ∂interval := by
    have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => Beta.weight b a t*g t) 1
    rw [sub_self, sub_zero] at e
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Beta.weight, sub_sub_cancel] at e
    simpa only [interval, Beta.weight, mul_comm (((1:ℝ)-_ )^(b-1)) (_ ^ (a-1))] using e
  have hz : Beta.Z a b = Beta.Z b a := by simpa only [mul_one] using k (fun _ => 1)
  rw [average,average,Beta.integral_law ha hb,Beta.integral_law hb ha,hz,k]

theorem beta_product (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hf : ∀ t, |f t| ≤ C) :
    average (fun s => average (fun t => f (s*t)) b c) (b+c) a =
      average f b (a+c) := by
  rw [← complement ha (add_pos hb hc)]
  exact complement_product ha hb hc hm hf

end Scaling

end ProjectiveMomentLifting.Blocks
