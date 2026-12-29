import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Law (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

def mean (a : Law ι) (x : ι → E) := ∑ i, a.w i • x i

def pairAvg (a b : Law ι) (f : ι → ι → ℝ) :=
  ∑ i, ∑ j, a.w i * b.w j * f i j

theorem avg_mono (a b : Law ι) {f g : ι → ι → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    pairAvg a b f ≤ pairAvg a b g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (a.pos i) (b.pos j))

theorem avg_const (a b : Law ι) (c : ℝ) : pairAvg a b (fun _ _ => c) = c := by
  simp only [pairAvg, ← Finset.sum_mul, ← Finset.mul_sum, a.mass, b.mass, mul_one, one_mul]

theorem avg_add (a b : Law ι) (f g : ι → ι → ℝ) :
    pairAvg a b (fun i j => f i j + g i j) = pairAvg a b f + pairAvg a b g := by
  simp only [pairAvg, mul_add, Finset.sum_add_distrib]

theorem avg_mul (a b : Law ι) (r : ℝ) (f : ι → ι → ℝ) :
    pairAvg a b (fun i j => r * f i j) = r * pairAvg a b f := by
  simp only [pairAvg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem avg_swap (a b : Law ι) (f : ι → ι → ℝ) :
    pairAvg a b (fun i j => f j i) = pairAvg b a f := by
  unfold pairAvg
  rw [Finset.sum_comm]
  simp only [mul_comm (a.w _) (b.w _)]

theorem avg_prod (a b : Law ι) (f g : ι → ℝ) :
    pairAvg a b (fun i j => f i * g j) = (∑ i, a.w i * f i) * ∑ j, b.w j * g j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem inner_mean (a : Law ι) (x : ι → E) (y : E) :
    ∑ i, a.w i * ⟪y, x i⟫ = ⟪y, mean a x⟫ := by
  simp [mean, inner_sum, real_inner_smul_right]

theorem avg_row (a b : Law ι) (x : ι → E) (f : ι → ℝ) :
    pairAvg a b (fun i j => f i * ⟪x i, x j⟫) =
      ∑ i, a.w i * (f i * ⟪x i, mean b x⟫) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_mean, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

def overlap (x : ι → E) (i j : ι) : ℝ := ⟪x i, x j⟫

theorem avg_overlap (a b : Law ι) (x : ι → E) :
    pairAvg a b (overlap x) = ⟪mean a x, mean b x⟫ := by
  have e := avg_row a b x (fun _ => 1)
  simp only [one_mul] at e
  unfold overlap
  rw [e, real_inner_comm]
  simpa only [real_inner_comm (mean b x)] using inner_mean a x (mean b x)

def second (x : ι → E) (i j : ι) := overlap x i j ^ 2

def shift (x : ι → E) (m : E) (i : ι) := ⟪x i, m⟫ - ⟪m,m⟫ / 2

theorem shift_mean (a : Law ι) (x : ι → E) {m : E} (ha : mean a x = m) :
    ∑ i, a.w i * shift x m i = ⟪m,m⟫ / 2 := by
  simp only [shift, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, a.mass]
  have e := inner_mean a x m
  rw [ha] at e
  simp only [real_inner_comm (x _) m] at e
  linarith

theorem avg_left (a b : Law ι) (f : ι → ℝ) :
    pairAvg a b (fun i _ => f i) = ∑ i, a.w i * f i := by
  simp only [pairAvg, ← Finset.sum_mul, ← Finset.mul_sum, b.mass, mul_one]

theorem recenter (a b : Law ι) (x : ι → E) {m : E} (ha : mean a x = m)
    (hb : mean b x = m) :
    pairAvg a b (second (fun i => x i - m)) = pairAvg a b (second x) +
      (∑ i, a.w i * shift x m i ^ 2) + (∑ i, b.w i * shift x m i ^ 2) +
      2 * (⟪m,m⟫/2 * (⟪m,m⟫/2)) -
      2 * (∑ i, a.w i * (shift x m i * ⟪x i,m⟫)) -
      2 * (∑ i, b.w i * (shift x m i * ⟪x i,m⟫)) := by
  have e : second (fun i => x i - m) = fun i j =>
      second x i j + shift x m i ^ 2 + shift x m j ^ 2 +
      2 * (shift x m i * shift x m j) +
      (-2) * (shift x m i * ⟪x i,x j⟫) +
      (-2) * (shift x m j * ⟪x j,x i⟫) := by
    funext i j
    simp only [second, overlap, shift, inner_sub_left, inner_sub_right,
      real_inner_comm m (x j), real_inner_comm (x j) (x i)]
    ring
  rw [e]
  simp only [avg_add, avg_mul]
  rw [avg_swap a b (fun i _ => shift x m i ^ 2),
      avg_swap a b (fun i j => shift x m i * ⟪x i,x j⟫),
      avg_left, avg_left, avg_prod, shift_mean a x ha, shift_mean b x hb,
      avg_row, avg_row, ha, hb]
  ring

theorem variance (a : Law ι) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    {m : E} (ha : mean a x = m) :
    (∑ i, a.w i * ‖x i - m‖ ^ 2) = 1 - ⟪m,m⟫ := by
  simp only [norm_sub_sq_real, hx, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, a.mass, one_pow, one_mul]
  have h := inner_mean a x m
  rw [ha] at h
  simp only [real_inner_comm (x _) m] at h
  simp_rw [← mul_assoc, mul_comm (a.w _) (2:ℝ), mul_assoc, ← Finset.mul_sum, h,
    real_inner_self_eq_norm_sq]
  ring

theorem second_gap (a b : Law ι) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (hab : mean a x = mean b x) :
    (pairAvg a a (second x) + pairAvg b b (second x))/2 - pairAvg a b (second x)
      ≤ (1 - ⟪mean b x,mean b x⟫)^2 := by
  let z := fun i => x i - mean b x
  have bound (c : Law ι) (hc : mean c x = mean b x) :
      pairAvg c c (second z) ≤ (1 - ⟪mean b x,mean b x⟫)^2 := by
    rw [sq, ← variance c x hx hc, ← avg_prod c c (fun i => ‖z i‖^2) (fun i => ‖z i‖^2)]
    apply avg_mono
    intro i j
    simpa only [second, overlap, sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (z i) (z j)) 2
  have low : 0 ≤ pairAvg a b (second z) := by
    rw [← avg_const a b 0]
    exact avg_mono a b fun i j => sq_nonneg _
  have aa := bound a hab
  have bb := bound b rfl
  unfold z at aa bb low
  rw [recenter a a x hab hab] at aa
  rw [recenter b b x (m := mean b x) rfl rfl] at bb
  rw [recenter a b x hab rfl] at low
  linarith

end ProjectiveMomentLifting.Cyclic
