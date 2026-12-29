import ProjectiveMomentLifting.DimensionBounds
import ProjectiveMomentLifting.OddRows

/-!
# Testing the signed rows

The simplex bound applies to each Dirichlet row by averaging.
For tests vanishing at zero, padding is unnecessary. The final
inequality includes the cost of the distinguished axis.
-/

noncomputable section
namespace ProjectiveMomentLifting.Odd
open MeasureTheory Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def Test (d : ℕ) (f : ℝ → ℝ) (B b : ℝ) : Prop :=
  ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
    |(x.map f).sum - b| ≤ B

theorem sum_a (l : List Slot) : (l.map a).sum = (total l:ℝ)/2 := by
  unfold total
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add,Nat.cast_one]
    unfold a
    ring

theorem score_le {d : ℕ} {r : Rows} (hr : valid d r = true) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C)
    {B c : ℝ} (h : Test d f B c) :
    score r f ≤ (mass r:ℝ)*(B+c) := by
  induction r with
  | nil => simp [score,mass]
  | cons v r ih =>
    obtain ⟨w,l⟩ := v
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hr
    obtain ⟨⟨⟨hl,hd⟩,hs⟩,hr⟩ := hr
    have u := DimensionBounds.grouped_test (l.map a) (by simpa using hl) (by
      intro z hz
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
      exact ap p) hm hc (B := B+c) (by
        intro x hx hp he
        have hu := (abs_le.mp (h x (by simpa [hx] using hd) hp he)).2
        linarith)
    rw [List.map_map, List.map_congr_left (g := fun p => avg p f) (by
      intro p hp
      have e : (p.1:ℝ)+1+2*(p.2+1) = total l := by exact_mod_cast hs p hp
      have k : (l.map a).sum-a p = b p := by
        rw [sum_a]
        unfold a b
        linarith
      simp only [Function.comp_apply,k]
      rfl)] at u
    rw [score,mass,Nat.cast_add,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left u (by positivity)) (ih hr)

theorem score_neg (r : Rows) (f : ℝ → ℝ) :
    score r (fun t => -f t) = -score r f := by
  have e (l : List Slot) : (l.map fun p => avg p (fun t => -f t)).sum =
      -(l.map fun p => avg p f).sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]
      unfold avg
      rw [integral_neg]
      ring
  induction r with
  | nil => simp [score]
  | cons v r ih =>
    obtain ⟨w,l⟩ := v
    rw [score,e,ih,score]
    ring

theorem score_bound {d : ℕ} {r : Rows} (hr : valid d r = true) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C)
    {B c : ℝ} (h : Test d f B c) :
    |score r f - (mass r:ℝ)*c| ≤ (mass r:ℝ)*B := by
  have k := score_le hr hm.neg (fun t => (abs_neg _).trans_le (hc t))
    (B := B) (c := -c) (by
      intro x hx hp he
      have e : (x.map (fun t => -f t)).sum = -(x.map f).sum := by
        clear hx hp he
        induction x with
        | nil => simp
        | cons t l ih => simp [ih,add_comm]
      rw [e,neg_sub_neg,abs_sub_comm]
      exact h x hx hp he)
  rw [score_neg] at k
  rw [abs_le]
  constructor <;> linarith [score_le hr hm hc h]

def net (P N : Rows) := (mass P:ℝ)-mass N

theorem centered {d A U : ℕ} {P N : Rows} (cert : Certificate d A U P N)
    {f : ℝ → ℝ} (hm : Measurable f) {B c : ℝ} (hc : ∀ t, |f t| ≤ 6*B)
    (h : Test d f B c) (h0 : |c| ≤ B) :
    |(target d:ℝ)*avg (highSlot d) f - A*avg (baseSlot d) f -
      (net P N - unit)*c| ≤ (U:ℝ)*B := by
  have e := residual (by decide : 0 < error) cert.small hm hc
  rw [value_collect,value_collect] at e
  simp only [value,add_zero] at e
  have u : (unit:ℝ) + mass P + mass N + 6*error ≤ (U:ℝ) := by exact_mod_cast cert.cost
  have z := mul_le_mul_of_nonneg_right u ((abs_nonneg c).trans h0)
  have p := score_bound cert.pos hm hc h
  have n := score_bound cert.neg hm hc h
  unfold net
  rw [abs_le] at p n e h0 ⊢
  have y₁ := mul_le_mul_of_nonneg_left h0.1 (by positivity : (0:ℝ) ≤ unit)
  have y₂ := mul_le_mul_of_nonneg_left h0.2 (by positivity : (0:ℝ) ≤ unit)
  constructor <;> linarith

end ProjectiveMomentLifting.Odd
