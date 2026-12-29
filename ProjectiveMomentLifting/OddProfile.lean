import ProjectiveMomentLifting.OddTestRow

/-!
# Uniform control after removing an affine function

Subtract the line through the zero value and the distinguished
axis value. On the lower half interval use a triple with two
equal entries. On the upper half use a complementary pair first.
Taking suprema gives a bound of six times the frame radius.
-/

noncomputable section
namespace ProjectiveMomentLifting.Odd
open MeasureTheory Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def adjust (f : ℝ → ℝ) (v t : ℝ) :=
  (Icc (0:ℝ) 1).indicator (fun x => f x - f 0 - (v-f 0)*x) t

theorem adjust_eq (f : ℝ → ℝ) (v : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    adjust f v t = f t - f 0 - (v-f 0)*t := indicator_of_mem ht _

theorem adjust_meas {f : ℝ → ℝ} (hm : Measurable f) (v : ℝ) :
    Measurable (adjust f v) := by
  unfold adjust
  exact (hm.sub measurable_const |>.sub (measurable_const.mul measurable_id)).indicator
    measurableSet_Icc

theorem adjust_sum (f : ℝ → ℝ) (v : ℝ) (l : List ℝ)
    (hp : ∀ t ∈ l, 0 ≤ t) (hs : l.sum ≤ 1) :
    (l.map (adjust f v)).sum = (l.map f).sum - l.length*f 0 - (v-f 0)*l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hp x (by simp)
    have hl : ∀ t ∈ l, 0 ≤ t := fun t ht => hp t (by simp [ht])
    have hh := List.sum_nonneg hl
    rw [List.sum_cons] at hs
    rw [List.map_cons,List.sum_cons,ih hl (by linarith),adjust_eq f v ⟨hx,by linarith⟩,
      List.map_cons,List.sum_cons,List.length_cons,List.sum_cons]
    push_cast
    ring

theorem adjusted_test {d : ℕ} {f : ℝ → ℝ} {B b : ℝ} (v : ℝ)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B) :
    Test d (adjust f v) B (b-v-((d:ℝ)-1)*f 0) := by
  intro x hx hp he
  rw [adjust_sum f v x hp he.le,he]
  convert hs x hx hp he using 2
  ring

theorem uniform {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ} {C : ℝ} (hc : ∀ t, |f t| ≤ C)
    {B c v : ℝ} (h : Test d (adjust f v) B c) (h0 : |c| ≤ B) :
    ∀ t, |adjust f v t| ≤ 6*B := by
  let g := adjust f v
  have hb := (abs_nonneg _).trans h0
  have hc' := (abs_nonneg _).trans (hc 0)
  have hu : BddAbove (Set.range fun t => |g t|) := by
    refine ⟨C+C+|v-f 0|,?_⟩
    rintro _ ⟨t,rfl⟩
    change |adjust f v t| ≤ _
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · rw [adjust_eq f v ht]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg ht.1]
      exact add_le_add ((abs_sub _ _).trans (add_le_add (hc t) (hc 0)))
        (mul_le_of_le_one_right (abs_nonneg _) ht.2)
    · rw [adjust,indicator_of_not_mem ht,abs_zero]
      positivity
  let M := sSup (Set.range fun t => |g t|)
  have hm (t : ℝ) : |g t| ≤ M := le_csSup hu (Set.mem_range_self t)
  have low (t : ℝ) (ht : 0 ≤ t) (ht' : 2*t ≤ 1) : |g t| ≤ B+M/2 := by
    have u := h [t,t,1-2*t] (by simpa using hd)
      (by simp; constructor <;> linarith) (by simp; ring)
    change |g t + (g t + (g (1-2*t)+0)) - c| ≤ B at u
    rw [abs_le] at u ⊢
    constructor <;> linarith [abs_le.mp h0,abs_le.mp (hm (1-2*t))]
  have up : M ≤ 3*B+M/2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t,rfl⟩
    change |g t| ≤ _
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · by_cases k : 2*t ≤ 1
      · linarith [low t ht.1 k]
      have u := h [t,1-t] (by simp; omega)
        (by simp [ht.1,ht.2]) (by simp)
      change |g t + (g (1-t)+0) - c| ≤ B at u
      rw [abs_le] at u ⊢
      have j := abs_le.mp (low (1-t) (by linarith [ht.2]) (by linarith))
      constructor <;> linarith [abs_le.mp h0]
    · unfold g adjust
      rw [indicator_of_not_mem ht,abs_zero]
      linarith [(abs_nonneg _).trans (hm 0)]
  intro t
  exact (hm t).trans (by linarith)

end ProjectiveMomentLifting.Odd
