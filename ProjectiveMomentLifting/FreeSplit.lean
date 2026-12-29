import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Tangent bounds for signed truncated squares on at most four slots. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

def H (x : ℝ) := if x ≤ 1 then x^2 else 2*x-1

def F (z : ℝ) := H (max z 0) - H (max (-z) 0)

lemma H_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : H x + H y ≤ H (x+y) := by
  unfold H
  split_ifs <;> nlinarith [mul_nonneg hx hy, sq_nonneg (x-1), sq_nonneg (y-1)]

lemma H_sum {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ s, H (x i) ≤ H (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (add_le_add le_rfl ih).trans (H_add (hx i) (sum_nonneg fun j _ => hx j))

lemma tangent {x p : ℝ} (hp : p ≤ 1) : 2*p*x-p^2 ≤ H x := by
  unfold H
  split <;> nlinarith [sq_nonneg (x-p)]

lemma lower_sum {ι : Type} (s : Finset ι) (z : ι → ℝ) (n : ℕ)
    (hc : (s.filter fun i => 0 < z i).card ≤ n) {p : ℝ} (hp : p ≤ 1) :
    2*p*(∑ i ∈ s, max (z i) 0) - n*p^2 - H (∑ i ∈ s, max (-z i) 0) ≤
      ∑ i ∈ s, F (z i) := by
  simp only [F, sum_sub_distrib]
  apply sub_le_sub _ (H_sum s _ fun i => le_max_right _ _)
  have h := sum_le_sum (s := s) (f := fun i => 2*p*max (z i) 0 -
    (if 0 < z i then p^2 else 0)) (g := fun i => H (max (z i) 0)) (by
      intro i _
      dsimp only
      split
      · exact tangent hp
      · simp [max_eq_right (show z i ≤ 0 by linarith), H])
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const,nsmul_eq_mul] at h
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (show ((s.filter fun i => 0 < z i).card : ℝ) ≤ n by exact_mod_cast hc)
      (sq_nonneg p)) _) h

lemma pair_split {ι : Type} (s : Finset ι) (z : ι → ℝ)
    (hc : (s.filter fun i => 0 < z i).card ≤ 2)
    {h K : ℝ} (eh : ∑ i ∈ s, z i = h) (hh : h ≤ 1)
    (hk : (∑ i ∈ s, |z i|)^2 + 13/2 * (∑ i ∈ s, F (z i)) ≤ K) :
    -65/2*h^2 ≤ K ∧ (0 ≤ h → 17/4*h^2 ≤ K) := by
  let P := ∑ i ∈ s, max (z i) 0
  let N := ∑ i ∈ s, max (-z i) 0
  have ep : P-N = h := by
    rw [← eh, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [max_def]; split_ifs <;> linarith
  have en : P+N = ∑ i ∈ s, |z i| := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [abs_eq_max_neg]; simp only [max_def]; split_ifs <;> linarith
  have nn : 0 ≤ N := sum_nonneg fun i _ => le_max_right _ _
  have b : P^2/2-N^2 ≤ ∑ i ∈ s, F (z i) := by
    by_cases a : P ≤ 2
    · have l := lower_sum s z 2 hc (show P/2 ≤ 1 by linarith)
      change 2*(P/2)*P - (2:ℕ)*(P/2)^2 - H N ≤ _ at l
      norm_num at l
      unfold H at l
      split at l <;> nlinarith [sq_nonneg (N-1)]
    · have l := lower_sum s z 2 hc (le_refl 1)
      change 2*1*P - (2:ℕ)*1^2 - H N ≤ _ at l
      norm_num at l
      rw [H, if_neg (show ¬N ≤ 1 by linarith)] at l
      nlinarith [sq_nonneg (P-2), show (P-2)^2 ≤ (N-1)^2 by nlinarith]
  rw [← en] at hk
  constructor
  · nlinarith only [hk,b,sq_nonneg (P+6*h), congrArg (fun x : ℝ => x^2) ep,
      congrArg (fun x : ℝ => P*x) ep]
  · intro hh'
    rw [← ep] at hh'
    rw [← ep]
    nlinarith [mul_nonneg nn hh']

lemma many_positive {ι : Type} (s : Finset ι) (z : ι → ℝ)
    (hc : s.card ≤ 3) (hz : ∀ i ∈ s, 0 ≤ z i) {h : ℝ}
    (eh : ∑ i ∈ s, z i = h) (hh : h ≤ 1) :
    h^2/3 ≤ ∑ i ∈ s, F (z i) := by
  have l := lower_sum s z 3 ((card_filter_le _ _).trans hc) (show h/3 ≤ 1 by
    have : 0 ≤ h := eh ▸ sum_nonneg hz
    linarith)
  have a : (∑ i ∈ s, max (z i) 0) = h :=
    (sum_congr rfl fun i hi => max_eq_left (hz i hi)).trans eh
  have b : (∑ i ∈ s, max (-z i) 0) = 0 :=
    sum_eq_zero fun i hi => max_eq_right (neg_nonpos.mpr (hz i hi))
  rw [a,b] at l
  norm_num [H] at l
  linarith

lemma all_free (z : Fin 4 → ℝ) (hz : ∑ i, z i = 0) :
    -3 ≤ ∑ i, F (z i) := by
  have b (x : ℝ) : 2*x - (if 0 < x then 1 else 0) ≤ F x := by
    simp only [F,H,max_def]
    split_ifs <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
  obtain ⟨i,hi⟩ : ∃ i, ¬0 < z i := by
    by_contra! h
    exact (sum_pos (fun j _ => h j) univ_nonempty).ne' hz
  have c := card_lt_card (ssubset_iff_of_subset (filter_subset (fun j => 0 < z j) univ) |>.mpr
    ⟨i,mem_univ _,by simp [hi]⟩)
  simp only [card_univ,Fintype.card_fin] at c
  have l := sum_le_sum (s := univ) fun j _ => b (z j)
  rw [sum_sub_distrib, ← mul_sum,hz, ← sum_filter,sum_const,nsmul_eq_mul] at l
  have : ((univ.filter fun j => 0 < z j).card : ℝ) ≤ 3 := by
    exact_mod_cast (show (univ.filter fun j => 0 < z j).card ≤ 3 by omega)
  linarith
