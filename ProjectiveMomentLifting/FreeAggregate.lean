import ProjectiveMomentLifting.FreeHits
import Mathlib.Data.Fintype.Card

/-! A finite certificate for the ordinary branch of the detector. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

abbrev Row := Fin 4 → ℝ

/-- Two rows of squared moduli and the scaled real cross terms. -/
structure Table (x t z : Row) : Prop where
  xp : ∀ i, 0 ≤ x i
  tp : ∀ i, 0 ≤ t i
  cp : ∀ i, z i ^ 2 ≤ 25*x i*t i
  xs : ∑ i, x i = 1
  ts : ∑ i, t i = 1
  zs : ∑ i, z i = 0

variable {x t z : Row}

lemma Table.flip (a : Table x t z) : Table x t (fun i => -z i) :=
  ⟨a.xp,a.tp,fun i => by simpa using a.cp i,a.xs,a.ts,by simp [sum_neg_distrib,a.zs]⟩

lemma hit_total (a : Table x t z) (s : Finset (Fin 4))
    (hs : ∀ i ∈ s, Hit (t i) (z i)) {K : ℝ}
    (hk : -65/2*(-∑ i ∈ s, z i)^2 ≤ K ∧
      (0 ≤ -∑ i ∈ s, z i → 17/4*(-∑ i ∈ s, z i)^2 ≤ K)) :
    ∑ i ∈ s, ordinary (t i) (z i) ≤ (∑ i ∈ s, t i) + K/25 := by
  let I i := innerMass (t i) (z i)
  let B i := outerMass (t i) (z i)
  let L i := loss (t i) (z i)
  have h i hi := hit_est (a.tp i) (hs i hi)
  have bi (i) : 0 ≤ B i := by unfold B outerMass; split; exact a.tp i; exact le_rfl
  have he := sum_le_sum (s := s) fun i hi => (h i hi).2.2.2.1
  simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul,sum_neg_distrib] at he
  simp only [← div_eq_mul_inv] at he
  have ha : (∑ i ∈ s, I i)+(∑ i ∈ s, B i)+(∑ i ∈ s, L i) ≤ 1 := by
    simp only [L,loss,I,B,sum_sub_distrib]
    have e : ∑ i ∈ s, t i ≤ 1 := (sum_le_sum_of_subset_of_nonneg
      (subset_univ s) (fun i _ _ => a.tp i)).trans_eq a.ts
    linarith
  have hl : 0 ≤ ∑ i ∈ s, L i := sum_nonneg fun i hi => (h i hi).2.2.1
  have b := pair_budget (sum_nonneg (s := s) fun i hi => (h i hi).1)
    (sum_nonneg (s := s) fun i _ => bi i) hl ha he hk
  have v := sum_le_sum (s := s) fun i hi => (h i hi).2.2.2.2.2
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum] at v
  have e := square_sum s B bi
  unfold B at e b
  unfold L at hl b
  linarith only [v,e,b,hl]

lemma ordinary_upper (a : Table x t z) : ∑ i, ordinary (t i) (z i) ≤ 1 := by
  let s := univ.filter fun i => Hit (t i) (z i)
  let r := sᶜ
  have hs (i) (hi : i ∈ s) := (mem_filter.mp hi).2
  have hr : ∑ i ∈ r, ordinary (t i) (z i) = -(13/50)*(∑ i ∈ r, F (z i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    exact if_neg fun e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [← sum_add_sum_compl s,hr]
  by_cases e : s = ∅
  · have er : r = univ := by simp [r,e]
    rw [er,e,sum_empty]
    linarith [all_free z a.zs]
  have ct : (∑ i ∈ s, t i) + ∑ i ∈ r, t i = 1 := (sum_add_sum_compl s t).trans a.ts
  have cz : (∑ i ∈ r, z i) = -∑ i ∈ s, z i := by
    have : (∑ i ∈ s, z i) + ∑ i ∈ r, z i = 0 := (sum_add_sum_compl s z).trans a.zs
    linarith
  have zu : -(∑ i ∈ s, z i) ≤ 1 := by
    have b := sum_le_sum (s := s) fun i hi => (hit_est (a.tp i) (hs i hi)).2.2.2.2.1
    rw [sum_neg_distrib] at b
    linarith [show 0 ≤ ∑ i ∈ r, t i from sum_nonneg fun i _ => a.tp i]
  let K := 25*(∑ i ∈ r, t i)+13/2*(∑ i ∈ r, F (z i))
  have hk : (∑ i ∈ r, |z i|)^2+13/2*(∑ i ∈ r, F (z i)) ≤ K :=
    add_le_add (cross_budget r x t z a.xp a.tp a.cp a.xs) le_rfl
  suffices ∑ i ∈ s, ordinary (t i) (z i) ≤ (∑ i ∈ s, t i)+K/25 by
    unfold K at this
    linarith
  by_cases c : (r.filter fun i => 0 < z i).card ≤ 2
  · exact hit_total a s hs (pair_split r z c cz zu hk)
  have cr : r.card = 4-s.card := by simp [r,card_compl]
  have cs := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have cf := card_filter_le r (fun i => 0 < z i)
  have pr : ∀ i ∈ r, 0 ≤ z i := by
    have eq := eq_of_subset_of_card_le (filter_subset (fun i => 0 < z i) r) (by omega)
    intro i hi
    exact le_of_lt (mem_filter.mp (eq.symm ▸ hi : i ∈ r.filter fun j => 0 < z j)).2
  have m := many_positive r z (by omega) pr cz zu
  have v : (∑ i ∈ r, |z i|) = -∑ i ∈ s, z i :=
    (sum_congr rfl fun i hi => abs_of_nonneg (pr i hi)).trans cz
  have w : 0 ≤ -∑ i ∈ s, z i := cz ▸ sum_nonneg pr
  rw [v] at hk
  obtain ⟨i,ei⟩ := card_eq_one.mp (show s.card = 1 by omega)
  have hi := hs i (by simp [ei])
  rw [ei,sum_singleton,sum_singleton]
  rw [ei,sum_singleton] at m w hk ct
  exact hit_single (a.tp i) hi w (by unfold K; linarith) (by linarith)
