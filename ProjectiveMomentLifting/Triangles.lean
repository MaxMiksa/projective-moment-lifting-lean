import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset ComplexConjugate
namespace ProjectiveMomentLifting.Triangles

abbrev Row := ℂ × ℂ

def p (u : Row) : ℝ := ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2
def cross (u : Row) := u.1 * conj u.2
def X (u : Row) := ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2
def Y (u : Row) := 2 * (cross u).re
def T (u : Row) := 2 * (cross u).im
def z (u : Row) : ℂ := ⟨X u / p u, Y u / p u⟩
def t (u : Row) := T u / p u
def h (u : Row) := (z u ^ 3).re
def c (a : ℝ) := max 0 (2 - 10 * Real.sqrt (1 - a))
def f (u : Row) := (p u + c (p u)) * h u

theorem p_nonneg (u : Row) : 0 ≤ p u := by unfold p; positivity

private theorem norm_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem sphere (u : Row) : X u ^ 2 + Y u ^ 2 + T u ^ 2 = p u ^ 2 := by
  simp only [X, Y, T, p, cross, norm_sq, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem unit_ball (u : Row) : ‖z u‖ ^ 2 + t u ^ 2 ≤ 1 := by
  rw [norm_sq]
  change (X u / p u)^2 + (Y u / p u)^2 + (T u / p u)^2 ≤ 1
  by_cases hp : p u = 0
  · simp [hp]
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, sphere,
    div_self (pow_ne_zero 2 hp)]

theorem z_bound (u : Row) : ‖z u‖ ≤ 1 := by
  nlinarith [unit_ball u, sq_nonneg (t u)]

theorem h_bound (u : Row) : |h u| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow]
  simpa using pow_le_pow_left₀ (norm_nonneg _) (z_bound u) 3

theorem cubic (u v : Row) : |h u + h v| ≤ 3 * ‖z u + z v‖ := by
  unfold h
  rw [← Complex.add_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show z u ^ 3 + z v ^ 3 =
    (z u ^ 2 - z u * z v + z v ^ 2) * (z u + z v) by ring, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_pow, norm_pow, norm_mul]
  nlinarith [z_bound u, z_bound v, norm_nonneg (z u), norm_nonneg (z v),
    sq_nonneg (‖z u‖ - ‖z v‖)]

theorem coords (u : Row) :
    p u * (z u).re = X u ∧ p u * (z u).im = Y u ∧ p u * t u = T u := by
  by_cases hp : p u = 0
  · have hs := sphere u
    rw [hp] at hs
    have hx : X u = 0 := by nlinarith [sq_nonneg (Y u), sq_nonneg (T u)]
    have hy : Y u = 0 := by nlinarith [sq_nonneg (X u), sq_nonneg (T u)]
    have ht : T u = 0 := by nlinarith [sq_nonneg (X u), sq_nonneg (Y u)]
    simp [hp,hx,hy,ht]
  simp only [z,t]
  constructor
  · field_simp
  constructor <;> field_simp

def dot (u v : Row) := (z u).re * (z v).re + (z u).im * (z v).im + t u * t v

theorem self_dot {u : Row} (hu : 0 < p u) : dot u u = 1 := by
  unfold dot z t
  dsimp
  field_simp
  nlinarith [sphere u]

theorem overlap (u v : Row) :
    p u * p v * (1 + dot u v) =
      2 * ‖conj u.1 * v.1 + conj u.2 * v.2‖ ^ 2 := by
  calc
    _ = p u * p v + (p u * (z u).re) * (p v * (z v).re) +
        (p u * (z u).im) * (p v * (z v).im) + (p u * t u) * (p v * t v) := by
          unfold dot; ring
    _ = _ := by
      rw [(coords u).1,(coords v).1,(coords u).2.1,(coords v).2.1,
        (coords u).2.2,(coords v).2.2]
      simp only [X,Y,T,p,cross,norm_sq,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      ring

theorem pair_sq (u v : Row) : ‖z u + z v‖ ^ 2 ≤ 2 * (1 + dot u v) := by
  have a := unit_ball u
  have b := unit_ball v
  rw [norm_sq] at a b
  rw [norm_sq, Complex.add_re, Complex.add_im]
  unfold dot
  nlinarith [sq_nonneg (t u + t v)]

theorem geometry (u v : Row) :
    p u * p v * (h u + h v)^2 ≤ 36 * ‖conj u.1 * v.1 + conj u.2 * v.2‖ ^ 2 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) (cubic u v) 2
  rw [sq_abs] at a
  have b : (h u + h v)^2 ≤ 18 * (1 + dot u v) := by nlinarith [pair_sq u v]
  nlinarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (p_nonneg u) (p_nonneg v)), overlap u v]

variable {ι : Type*}

/-- The two orthonormal coordinate columns, with zero rows allowed. -/
structure Frame (s : Finset ι) (r : ι → Row) : Prop where
  first : ∑ i ∈ s, ‖(r i).1‖ ^ 2 = 1
  second : ∑ i ∈ s, ‖(r i).2‖ ^ 2 = 1
  orth : ∑ i ∈ s, cross (r i) = 0

variable {s : Finset ι} {r : ι → Row}

theorem Frame.mass (F : Frame s r) : ∑ i ∈ s, p (r i) = 2 := by
  simp only [p, sum_add_distrib, F.first, F.second]; norm_num

theorem Frame.balance (F : Frame s r) :
    (∑ i ∈ s, p (r i) * (z (r i)).re) = 0 ∧
    (∑ i ∈ s, p (r i) * (z (r i)).im) = 0 ∧
    (∑ i ∈ s, p (r i) * t (r i)) = 0 := by
  simp only [(coords _).1, (coords _).2.1, (coords _).2.2, X,Y,T, sum_sub_distrib,
    F.first,F.second, ← mul_sum, ← Complex.re_sum, ← Complex.im_sum, F.orth]
  simp

theorem Frame.energy (F : Frame s r) (v : Row) :
    ∑ i ∈ s, p (r i) * (1 + dot (r i) v) = 2 := by
  simp only [dot, mul_add, mul_one, ← mul_assoc, sum_add_distrib, ← sum_mul,
    F.balance.1, F.balance.2.1, F.balance.2.2, F.mass]
  ring

theorem Frame.le_one (F : Frame s r) {k : ι} (hk : k ∈ s) : p (r k) ≤ 1 := by
  rcases (p_nonneg (r k)).eq_or_lt with e|e
  · linarith
  have a : p (r k) * (1 + dot (r k) (r k)) ≤
      ∑ i ∈ s, p (r i) * (1 + dot (r i) (r k)) := by
    refine single_le_sum (f := fun i => p (r i) * (1 + dot (r i) (r k))) ?_ hk
    intro i _
    exact mul_nonneg (p_nonneg _) (by nlinarith [pair_sq (r i) (r k), sq_nonneg ‖z (r i) + z (r k)‖])
  rw [self_dot e, F.energy] at a
  linarith

theorem weighted_cauchy (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (x i)^2 := by
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => by ring)

theorem c_nonneg (a : ℝ) : 0 ≤ c a := le_max_left _ _
theorem c_mono : Monotone c := by
  intro a b hab
  exact max_le_max le_rfl (by linarith [Real.sqrt_le_sqrt (show 1 - b ≤ 1 - a by linarith)])

theorem inactive {a : ℝ} (ha : a ≤ 24 / 25) : c a = 0 := by
  apply max_eq_left
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 - a by linarith), Real.sqrt_nonneg (1 - a)]

theorem active {a : ℝ} (ha : 24 / 25 < a) (ha' : a ≤ 1) :
    c a = 2 - 10 * Real.sqrt (1 - a) := by
  apply max_eq_right
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr ha')]

variable [DecidableEq ι]

theorem Frame.main_part (F : Frame s r) {k : ι} (hk : k ∈ s)
    (high : 24 / 25 < p (r k)) :
    |∑ i ∈ s, p (r i) * h (r i)| ≤ 10 * Real.sqrt (1 - p (r k)) := by
  let e := 1 - p (r k)
  have he : 0 ≤ e := sub_nonneg.mpr (F.le_one hk)
  have he' : e < 1 / 25 := by unfold e; linarith
  have hm : ∑ i ∈ s.erase k, p (r i) = 1 + e := by
    unfold e
    linarith [sum_erase_add _ (fun i => p (r i)) hk,F.mass]
  have hd := sum_erase_add _ (fun i => p (r i) * (1 + dot (r i) (r k))) hk
  dsimp only at hd
  rw [F.energy, self_dot (show 0 < p (r k) by linarith)] at hd
  have hs : ∑ i ∈ s.erase k, p (r i) * (h (r i) + h (r k))^2 ≤ 36 * e := by
    calc
      _ ≤ ∑ i ∈ s.erase k, p (r i) * (1 + dot (r i) (r k)) * 18 := by
        apply sum_le_sum
        intro i _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (p_nonneg _)
        have a := pow_le_pow_left₀ (abs_nonneg _) (cubic (r i) (r k)) 2
        rw [sq_abs] at a
        nlinarith [pair_sq (r i) (r k)]
      _ = _ := by rw [← sum_mul]; unfold e; linarith
  have hc := weighted_cauchy (s.erase k) (fun i => p (r i))
    (fun i => h (r i) + h (r k)) (fun i => p_nonneg _)
  rw [hm] at hc
  let A := ∑ i ∈ s.erase k, p (r i) * (h (r i) + h (r k))
  have ha : A^2 ≤ 64 * e := by
    refine hc.trans ((mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1 + e)).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ he
    calc
      _ ≤ (1 + (1:ℝ) / 25) * 36 := mul_le_mul_of_nonneg_right (add_le_add le_rfl he'.le) (by norm_num)
      _ ≤ 64 := by norm_num
  have hb : |A| ≤ 8 * Real.sqrt e := by
    nlinarith [sq_abs A, Real.sq_sqrt he, Real.sqrt_nonneg e]
  have eq : ∑ i ∈ s, p (r i) * h (r i) = A - 2 * e * h (r k) := by
    unfold A
    simp only [mul_add, sum_add_distrib, ← sum_mul, hm]
    rw [← sum_erase_add _ (fun i => p (r i) * h (r i)) hk]
    unfold e
    ring
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * e)]
  change _ ≤ 10 * Real.sqrt e
  have : e ≤ Real.sqrt e := by
    have a : e ^ 2 ≤ e := by
      rw [sq]; exact mul_le_of_le_one_right he (he'.le.trans (by norm_num))
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt he]; exact a) (Real.sqrt_nonneg _)
  nlinarith [h_bound (r k)]

omit [DecidableEq ι] in
theorem Frame.activation_count (F : Frame s r) :
    (s.filter fun i => 24 / 25 < p (r i)).card ≤ 2 := by
  let a := s.filter fun i => 24 / 25 < p (r i)
  have ha : (a.card : ℝ) * (24 / 25) ≤ 2 := by
    calc
      _ = ∑ _i ∈ a, (24 / 25 : ℝ) := by simp
      _ ≤ ∑ i ∈ a, p (r i) := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i ∈ s, p (r i) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => p_nonneg _)
      _ = 2 := F.mass
  have : (a.card : ℝ) < 3 := by linarith
  have : a.card < 3 := by exact_mod_cast this
  exact Nat.le_of_lt_succ this

omit [DecidableEq ι] in
theorem Frame.complex_balance (F : Frame s r) :
    ∑ i ∈ s, (p (r i) : ℂ) * z (r i) = 0 := by
  apply Complex.ext
  · simpa [Complex.re_sum] using F.balance.1
  · simpa [Complex.im_sum] using F.balance.2.1

/-- The remaining rows cancel the weighted pair. Restoring unit weights
costs at most the same residual mass once more. -/
theorem Frame.two_peaks (F : Frame s r) {k j : ι} (hk : k ∈ s) (hj : j ∈ s.erase k)
    (pk : 24 / 25 < p (r k)) (pj : 24 / 25 < p (r j)) :
    |h (r k) + h (r j)| ≤ 1 / 4 := by
  let a := (s.erase k).erase j
  let g := fun i => (p (r i) : ℂ) * z (r i)
  have hm : ∑ i ∈ a, p (r i) = 2 - p (r k) - p (r j) := by
    unfold a
    linarith [sum_erase_add _ (fun i => p (r i)) hk,
      sum_erase_add _ (fun i => p (r i)) hj,F.mass]
  have hz : (∑ i ∈ a, g i) + g j + g k = 0 := by
    unfold a
    rw [sum_erase_add _ g hj, sum_erase_add _ g hk]
    exact F.complex_balance
  have hr : ‖∑ i ∈ a, g i‖ ≤ 2 - p (r k) - p (r j) := by
    rw [← hm]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p_nonneg _)]
    exact mul_le_of_le_one_right (p_nonneg _) (z_bound _)
  have he : (p (r k) : ℂ) * (z (r k) + z (r j)) =
      ((p (r k) - p (r j) : ℝ) : ℂ) * z (r j) - ∑ i ∈ a, g i := by
    rw [add_assoc] at hz
    rw [eq_neg_of_add_eq_zero_left hz, Complex.ofReal_sub]
    unfold g
    ring
  have hq : ‖z (r k) + z (r j)‖ ≤ 1 / 12 := by
    have b := norm_sub_le (((p (r k) - p (r j) : ℝ) : ℂ) * z (r j)) (∑ i ∈ a, g i)
    rw [← he, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (p_nonneg _)] at b
    have d := mul_le_of_le_one_right (abs_nonneg (p (r k) - p (r j))) (z_bound (r j))
    have l : |p (r k) - p (r j)| ≤ 2 * p (r k) / 24 - (2 - p (r k) - p (r j)) := by
      rw [abs_le]; constructor <;> linarith
    apply le_of_mul_le_mul_left _ (show 0 < p (r k) by linarith)
    linarith
  exact (cubic _ _).trans (by linarith)

theorem Frame.compensation (F : Frame s r) {k : ι} (hk : k ∈ s)
    (high : 24 / 25 < p (r k)) (top : ∀ i ∈ s, p (r i) ≤ p (r k)) :
    |∑ i ∈ s, c (p (r i)) * h (r i)| ≤ c (p (r k)) := by
  let g := fun i => c (p (r i)) * h (r i)
  rw [← sum_erase_add _ g hk]
  by_cases ex : ∃ j ∈ s.erase k, 24 / 25 < p (r j)
  · obtain ⟨j, hj, pj⟩ := ex
    have small : ∑ i ∈ (s.erase k).erase j, g i = 0 := by
      apply sum_eq_zero
      intro i hi
      have a : p (r i) ≤ ∑ l ∈ (s.erase k).erase j, p (r l) :=
        single_le_sum (f := fun l => p (r l)) (fun _ _ => p_nonneg _) hi
      have b : p (r i) ≤ 24 / 25 := by
        linarith [F.mass, sum_erase_add _ (fun l => p (r l)) hk,
          sum_erase_add _ (fun l => p (r l)) hj]
      simp [g, inactive b]
    have ord := c_mono (top j (mem_of_mem_erase hj))
    rw [← sum_erase_add _ g hj, small, zero_add]
    have e : g j + g k = (c (p (r k)) - c (p (r j))) * h (r k) +
        c (p (r j)) * (h (r k) + h (r j)) := by unfold g; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ord), abs_of_nonneg (c_nonneg _)]
    nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr ord) (h_bound (r k)),
      mul_le_of_le_one_right (c_nonneg (p (r j))) ((F.two_peaks hk hj high pj).trans (by norm_num))]
  · have zero : ∑ i ∈ s.erase k, g i = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [g, inactive (le_of_not_gt (fun a => ex ⟨i,hi,a⟩) : p (r i) ≤ 24 / 25)]
    rw [zero, zero_add]
    unfold g
    rw [abs_mul, abs_of_nonneg (c_nonneg _)]
    exact mul_le_of_le_one_right (c_nonneg _) (h_bound _)

omit [DecidableEq ι] in
theorem Frame.all_bases (F : Frame s r) : |∑ i ∈ s, f (r i)| ≤ 2 := by
  classical
  by_cases ex : ∃ j ∈ s, 24 / 25 < p (r j)
  · obtain ⟨j,hj,pj⟩ := ex
    obtain ⟨k,hk,top⟩ := exists_max_image s (fun i => p (r i)) ⟨j,hj⟩
    have high := pj.trans_le (top j hj)
    simp only [f,add_mul,sum_add_distrib]
    refine (abs_add_le _ _).trans ((add_le_add (F.main_part hk high)
      (F.compensation hk high top)).trans ?_)
    rw [active high (F.le_one hk)]
    linarith
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← F.mass]
    apply sum_le_sum
    intro i hi
    have low : p (r i) ≤ 24 / 25 := le_of_not_gt fun a => ex ⟨i,hi,a⟩
    rw [f, inactive low, add_zero, abs_mul, abs_of_nonneg (p_nonneg _)]
    exact mul_le_of_le_one_right (p_nonneg _) (h_bound _)

theorem f_bound {u : Row} (hu : p u ≤ 1) : |f u| ≤ 3 := by
  rw [f,abs_mul,abs_of_nonneg (add_nonneg (p_nonneg _) (c_nonneg _))]
  refine (mul_le_of_le_one_right (add_nonneg (p_nonneg _) (c_nonneg _)) (h_bound _)).trans ?_
  have hc : c (p u) ≤ 2 := max_le (by norm_num) (by linarith [Real.sqrt_nonneg (1 - p u)])
  linarith

def realRow (x y : ℝ) : Row := (x,y)

theorem real_mass (x y : ℝ) : p (realRow x y) = x^2 + y^2 := by
  simp [p,realRow,norm_sq]

theorem real_value (x y : ℝ) (hu : x^2 + y^2 = 1) :
    f (realRow x y) = 3 * ((x^2 - y^2)^3 - 3 * (x^2 - y^2) * (2*x*y)^2) := by
  simp only [f,h,z,real_mass,hu]
  norm_num [c,X,Y,cross,realRow,norm_sq, pow_succ]
  ring

def a0 := realRow 1 0
def a1 := realRow (-1/2) (Real.sqrt 3 / 2)
def a2 := realRow (-1/2) (-Real.sqrt 3 / 2)
def b0 := realRow 0 1
def b1 := realRow (-(Real.sqrt 3 / 2)) (-1/2)
def b2 := realRow (Real.sqrt 3 / 2) (-1/2)

def plus (g : Row → ℝ) := (g a0 + g a1 + g a2) / 3
def minus (g : Row → ℝ) := (g b0 + g b1 + g b2) / 3
def gap (g : Row → ℝ) := plus g - minus g

theorem unit_rows : p a0 = 1 ∧ p a1 = 1 ∧ p a2 = 1 ∧
    p b0 = 1 ∧ p b1 = 1 ∧ p b2 = 1 := by
  norm_num [a0,a1,a2,b0,b1,b2,real_mass,div_pow,Real.sq_sqrt]

theorem values : f a0 = 3 ∧ f a1 = 3 ∧ f a2 = 3 ∧
    f b0 = -3 ∧ f b1 = -3 ∧ f b2 = -3 := by
  unfold a0 a1 a2 b0 b1 b2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [real_value]
    all_goals norm_num [mul_pow,div_pow,Real.sq_sqrt]

theorem gap_f : gap f = 6 := by
  obtain ⟨A,B,C,D,E,G⟩ := values
  norm_num [gap,plus,minus,A,B,C,D,E,G]

/-- Real coordinates of a Hermitian form restricted to the plane. -/
def quad (a b d e : ℝ) (u : Row) :=
  a * ‖u.1‖^2 + b * ‖u.2‖^2 + d * Y u + e * T u

theorem covariance (a b d e : ℝ) :
    plus (quad a b d e) = (a + b) / 2 ∧ minus (quad a b d e) = (a + b) / 2 := by
  have hr (x y : ℝ) : quad a b d e (realRow x y) =
      a*x^2 + b*y^2 + d*(2*(x*y)) := by
    simp [quad,realRow,Y,T,cross,norm_sq]
  norm_num [plus,minus,a0,a1,a2,b0,b1,b2,hr,div_pow,Real.sq_sqrt]
  constructor <;> ring

theorem D_lower (q : Row → ℝ) (hq : plus q = minus q) {R : ℝ}
    (bound : ∀ u, p u = 1 → |f u - q u| ≤ R) : 3 ≤ R := by
  obtain ⟨a,b,d,e,g,j⟩ := unit_rows
  have ha := (abs_le.mp (bound _ a)).2
  have hb := (abs_le.mp (bound _ b)).2
  have hd := (abs_le.mp (bound _ d)).2
  have he := (abs_le.mp (bound _ e)).1
  have hg := (abs_le.mp (bound _ g)).1
  have hj := (abs_le.mp (bound _ j)).1
  have hf := gap_f
  unfold gap plus minus at hf
  unfold plus minus at hq
  linarith

theorem D_exact : IsLeast {R : ℝ | ∃ a b d e : ℝ, ∀ u, p u ≤ 1 →
    |f u - quad a b d e u| ≤ R} 3 := by
  constructor
  · refine ⟨0,0,0,0,fun u hu => ?_⟩
    simpa [quad] using f_bound hu
  · rintro R ⟨a,b,d,e,hr⟩
    obtain ⟨h₁,h₂⟩ := covariance a b d e
    exact D_lower _ (h₁.trans h₂.symm) fun u hu => hr u hu.le

omit [DecidableEq ι] in
/-- A finite signed combination can be tested just on this function. -/
theorem lift_lower {κ : Type*} (b : Finset κ) (w : κ → ℝ) (rows : κ → ι → Row)
    (frames : ∀ j ∈ b, Frame s (rows j))
    (test : ∑ j ∈ b, w j * (∑ i ∈ s, f (rows j i)) = gap f) :
    3 ≤ ∑ j ∈ b, |w j| := by
  have a : |gap f| ≤ (∑ j ∈ b, |w j|) * 2 := by
    rw [← test,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (frames j hj).all_bases (abs_nonneg _)
  rw [gap_f,abs_of_pos (by norm_num : (0:ℝ) < 6)] at a
  linarith

def e := a0
def g := a1
def k := a2
def turn (u : Row) : Row := (-u.2,u.1)

theorem f_e : f e = 3 := values.1
theorem f_g : f g = 3 := values.2.1
theorem f_k : f k = 3 := values.2.2.1
theorem f_turn_e : f (turn e) = -3 := by
  rw [show turn e = b0 by simp [turn,e,a0,b0,realRow]]
  exact values.2.2.2.1
theorem f_turn_g : f (turn g) = -3 := by
  rw [show turn g = b1 by simp [turn,g,a1,b1,realRow]]
  exact values.2.2.2.2.1
theorem f_turn_k : f (turn k) = -3 := by
  rw [show turn k = b2 by simp [turn,k,a2,b2,realRow,neg_div]]
  exact values.2.2.2.2.2

theorem turn_realRow (x y : ℝ) : turn (realRow x y) = realRow (-y) x := by
  simp [turn,realRow]

theorem phase (u : Row) (w : ℂ) (hw : ‖w‖ = 1) :
    f (w * u.1, w * u.2) = f u := by
  have hc : cross (w * u.1, w * u.2) = cross u := by
    have he : w * conj w = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hw]; simp
    simp only [cross,map_mul]
    calc
      _ = (w * conj w) * (u.1 * conj u.2) := by ring
      _ = _ := by rw [he,one_mul]
  simp only [f,h,z,Y,hc,X,p,norm_mul,hw,one_mul]

theorem continuous_f : Continuous f := by
  have hp : Continuous p := by unfold p; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : p u = 0
  · have hz : c (p u) = 0 := inactive (by rw [hu]; norm_num)
    have hv : f u = 0 := by rw [f,hz,hu]; ring
    rw [ContinuousAt,hv]
    apply squeeze_zero_norm (a := fun v => p v + c (p v))
    · intro v
      rw [Real.norm_eq_abs,f,abs_mul,abs_of_nonneg (add_nonneg (p_nonneg _) (c_nonneg _))]
      exact mul_le_of_le_one_right (add_nonneg (p_nonneg _) (c_nonneg _)) (h_bound _)
    · have hh := (hp.add (hc.comp hp)).continuousAt (x := u)
      simpa [ContinuousAt,Function.comp_def,hz,hu,show c 0 = 0 from inactive (by norm_num)] using hh
  · have hx : Continuous X := by unfold X; fun_prop
    have hy : Continuous Y := by
      have hcon : Continuous (fun u : Row => conj u.2) := Complex.continuous_conj.comp continuous_snd
      exact continuous_const.mul (Complex.continuous_re.comp (continuous_fst.mul hcon))
    have hz : ContinuousAt z u := by
      have he : z = fun v => ((X v / p v : ℝ) : ℂ) + ((Y v / p v : ℝ) : ℂ) * Complex.I := by
        funext v; apply Complex.ext <;> simp [z]
      rw [he]
      exact (Complex.continuous_ofReal.continuousAt.comp (hx.continuousAt.div hp.continuousAt hu)).add
        ((Complex.continuous_ofReal.continuousAt.comp (hy.continuousAt.div hp.continuousAt hu)).mul
          continuousAt_const)
    unfold f h
    fun_prop

theorem f_zero : f (0,0) = 0 := by
  have hp : p (0,0) = 0 := by simp [p]
  rw [f,hp,inactive (by norm_num : (0:ℝ) ≤ 24/25)]
  ring

def horizontal (a : ℝ) := realRow (Real.sqrt a) 0
def vertical (a : ℝ) := realRow 0 (Real.sqrt a)

theorem axes {a : ℝ} (ha : 0 < a) (hb : a ≤ 24/25) :
    f (horizontal a) = a ∧ f (vertical a) = -a := by
  have hx : p (horizontal a) = a := by simp [horizontal,real_mass,Real.sq_sqrt ha.le]
  have hy : p (vertical a) = a := by simp [vertical,real_mass,Real.sq_sqrt ha.le]
  have zx : z (horizontal a) = 1 := by
    unfold z
    rw [hx]
    apply Complex.ext <;> simp [X,Y,horizontal,realRow,cross,norm_sq,Real.sq_sqrt ha.le,ha.ne']
  have zy : z (vertical a) = -1 := by
    unfold z
    rw [hy]
    apply Complex.ext <;> simp [X,Y,vertical,realRow,cross,norm_sq,Real.sq_sqrt ha.le,ha.ne',neg_div]
  norm_num [f,h,hx,hy,zx,zy,inactive hb]

def splitRows (i j l : ι) (u v w : Row) (m : ι) : Row :=
  if m = i then u else if m = j then v else if m = l then w else (0,0)

theorem split_sum {M : Type*} [AddCommMonoid M] (G : Row → M) (hz : G (0,0) = 0)
    {i j l : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) (hl : l ∈ (s.erase i).erase j)
    (u v w : Row) :
    (∑ m ∈ s, G (splitRows i j l u v w m)) = G u + G v + G w := by
  let a := fun m => G (splitRows i j l u v w m)
  have h0 : ∑ m ∈ ((s.erase i).erase j).erase l, a m = 0 := by
    apply sum_eq_zero
    intro m hm
    simp only [mem_erase] at hm
    simp only [a,splitRows,if_neg hm.1,if_neg hm.2.1,if_neg hm.2.2.1,hz]
  simp only [mem_erase] at hj hl
  have hj' : j ∈ s.erase i := mem_erase.mpr hj
  have hl' : l ∈ (s.erase i).erase j := mem_erase.mpr ⟨hl.1,mem_erase.mpr hl.2⟩
  rw [← sum_erase_add _ a hi,← sum_erase_add _ a hj',← sum_erase_add _ a hl',h0]
  simp [a,splitRows,hj.1,hl.1,hl.2.1,add_assoc,add_comm,add_left_comm]

theorem sharp {i j l : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) (hl : l ∈ (s.erase i).erase j) :
    (∃ r : ι → Row, Frame s r ∧ ∑ m ∈ s, f (r m) = 2) ∧
    (∃ r : ι → Row, Frame s r ∧ ∑ m ∈ s, f (r m) = -2) := by
  have A := axes (a := 1/3) (by norm_num) (by norm_num)
  have B := axes (a := 2/3) (by norm_num) (by norm_num)
  constructor
  · refine ⟨splitRows i j l e (vertical (1/3)) (vertical (2/3)),?_,?_⟩
    · constructor
      · rw [split_sum (fun u => ‖u.1‖^2) (by simp) hi hj hl]
        norm_num [e,a0,vertical,realRow,norm_sq]
      · rw [split_sum (fun u => ‖u.2‖^2) (by simp) hi hj hl]
        norm_num [e,a0,vertical,realRow,norm_sq,Real.sq_sqrt,div_pow,sq_abs]
      · rw [split_sum cross (by simp [cross]) hi hj hl]
        simp [cross,e,a0,vertical,realRow]
    · rw [split_sum f f_zero hi hj hl,f_e,A.2,B.2]
      norm_num
  · refine ⟨splitRows i j l (turn e) (horizontal (1/3)) (horizontal (2/3)),?_,?_⟩
    · constructor
      · rw [split_sum (fun u => ‖u.1‖^2) (by simp) hi hj hl]
        norm_num [turn,e,a0,horizontal,realRow,norm_sq,Real.sq_sqrt,div_pow,sq_abs]
      · rw [split_sum (fun u => ‖u.2‖^2) (by simp) hi hj hl]
        norm_num [turn,e,a0,horizontal,realRow,norm_sq]
      · rw [split_sum cross (by simp [cross]) hi hj hl]
        simp [cross,turn,e,a0,horizontal,realRow]
    · rw [split_sum f f_zero hi hj hl,f_turn_e,A.1,B.1]
      norm_num

theorem Delta_exact {i j l : ι} (hi : i ∈ s) (hj : j ∈ s.erase i)
    (hl : l ∈ (s.erase i).erase j) :
    IsLeast {R : ℝ | ∃ b : ℝ, ∀ r : ι → Row, Frame s r → |(∑ m ∈ s, f (r m)) - b| ≤ R} 2 := by
  constructor
  · exact ⟨0,fun _ hr => by simpa using hr.all_bases⟩
  · rintro R ⟨b,hb⟩
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := sharp hi hj hl
    linarith [(abs_le.mp (hb u hu)).2,(abs_le.mp (hb v hv)).1]

omit [DecidableEq ι] in
theorem all_unitary {κ : Type*} [DecidableEq κ] (U : ι → κ → ℂ)
    (unitary : ∀ a b, ∑ i ∈ s, U i a * conj (U i b) = if a = b then 1 else 0)
    {a b : κ} (hab : a ≠ b) : |∑ i ∈ s, f (U i a,U i b)| ≤ 2 := by
  have hn (j : κ) : ∑ i ∈ s, ‖U i j‖^2 = 1 := by
    have h₁ := unitary j j
    rw [if_pos rfl] at h₁
    simp only [Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_sum] at h₁
    exact_mod_cast h₁
  have hf : Frame s (fun i => (U i a,U i b)) :=
    ⟨hn a,hn b,by simpa [cross,hab] using unitary a b⟩
  exact hf.all_bases

open MeasureTheory

omit [DecidableEq ι] in
/-- For the Jordan parts the mass sum on the right is total variation. -/
theorem measure_lower {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (rows : Ω → ι → Row)
    (frames : ∀ x, Frame s (rows x))
    (test : (∫ x, ∑ i ∈ s, f (rows x i) ∂μ) - (∫ x, ∑ i ∈ s, f (rows x i) ∂ν) = gap f) :
    3 ≤ μ.real Set.univ + ν.real Set.univ := by
  have bound (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      |∫ x, ∑ i ∈ s, f (rows x i) ∂ρ| ≤ 2 * ρ.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact (frames x).all_bases)
  rw [gap_f] at test
  linarith [(abs_le.mp (bound μ)).2,(abs_le.mp (bound ν)).1]

/-- A uniform approximation estimate tested at the optimal centered radius. -/
theorem quotient_lower {i j l : ι} (hi : i ∈ s) (hj : j ∈ s.erase i)
    (hl : l ∈ (s.erase i).erase j) {C : ℝ}
    (estimate : ∀ R : ℝ, (∃ b : ℝ, ∀ r : ι → Row, Frame s r →
      |(∑ m ∈ s, f (r m)) - b| ≤ R) →
      ∃ a b d t : ℝ, ∀ u, p u = 1 → |f u - quad a b d t u| ≤ C * R) :
    3 / 2 ≤ C := by
  obtain ⟨a,b,d,t,ht⟩ := estimate 2 (Delta_exact hi hj hl).1
  obtain ⟨h₁,h₂⟩ := covariance a b d t
  linarith [D_lower _ (h₁.trans h₂.symm) ht]

end ProjectiveMomentLifting.Triangles
