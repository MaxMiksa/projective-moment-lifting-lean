import ProjectiveMomentLifting.FreeAggregate

/-! Rigidity at the exceptional rays and the full compensation certificate. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

def Small (t z : ℝ) : Prop := t = 1/4000001 ∧ z = -10000/4000001
def Large (t z : ℝ) : Prop := t = 1/26 ∧ z = 25/26

instance smallDec (t z : ℝ) : Decidable (Small t z) := by unfold Small; infer_instance
instance largeDec (t z : ℝ) : Decidable (Large t z) := by unfold Large; infer_instance

def value (t z : ℝ) : ℝ :=
  if Small t z then -(1+3999952/4000001)
  else if Small t (-z) then 1+3999952/4000001
  else if Large t z then -(1+25/26+(13/5*(25/26)-13/10)/25)
  else if Large t (-z) then 1+25/26+(13/5*(25/26)-13/10)/25
  else ordinary t z

lemma value_neg (t z : ℝ) : value t (-z) = -value t z := by
  simp only [value,neg_neg,ordinary_neg]
  split_ifs <;> first | ring1 | (simp only [Small,Large] at *; linarith)

lemma value_hit {t z : ℝ} (h : Hit t z) :
    value t z = payment t z - payment t (-z) := by
  rw [value,ordinary,if_pos h]
  split_ifs <;> try rfl
  all_goals simp only [Small,Large] at *
  all_goals rcases h with e|e|e|e <;> linarith

lemma inner_value {t : ℝ} (ht : 0 ≤ t) :
    value t (t/400) = t-3/250000*t := by
  rw [value_hit (t := t) (z := t/400) (Or.inl rfl)]
  by_cases e : t = 0
  · subst t; norm_num [payment]
  have h := lt_of_le_of_ne ht (Ne.symm e)
  simp only [payment,if_true]
  split_ifs <;> linarith

lemma outer_value {t : ℝ} (ht : 0 ≤ t) :
    value t (-t) = t+bonus t/25 := by
  rw [value_hit (t := t) (z := -t) (Or.inr (Or.inl rfl))]
  by_cases e : t = 0
  · subst t; norm_num [payment,bonus]
  have h := lt_of_le_of_ne ht (Ne.symm e)
  simp only [payment,if_true,neg_neg]
  split_ifs <;> linarith

variable {x t z : Row}

/-- The exceptional slot consumes the entire sum of a nonnegative residual. -/
lemma rigid (a : Table x t z) (j : Fin 4) (r : ℝ)
    (h : 25+r^2 ≤ 25*x j - 2*r*z j + r^2*t j) :
    ∀ i ∈ univ.erase j, z i = r*t i := by
  let D i := 25*x i - 2*r*z i + r^2*t i
  have id (i) : (z i-r*t i)^2 ≤ D i*t i := by
    unfold D
    nlinarith only [a.cp i]
  have hn (i) : 0 ≤ D i := by
    rcases (a.tp i).eq_or_lt with e|e
    · have hz : z i = 0 := by have l := a.cp i; rw [← e] at l; nlinarith
      unfold D
      rw [← e,hz]
      linarith [a.xp i]
    exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (id i)) e
  have s : ∑ i, D i = 25+r^2 := by
    simp only [D,sum_sub_distrib,sum_add_distrib,← mul_sum,a.xs,a.zs,a.ts]
    ring
  have b := add_sum_erase univ D (mem_univ j)
  intro i hi
  have l := single_le_sum (f := D) (fun k _ => hn k) hi
  have e : D i = 0 := by change 25+r^2 ≤ D j at h; linarith [hn i]
  have v := id i
  rw [e] at v
  nlinarith [sq_nonneg (z i-r*t i)]

lemma small_sum (a : Table x t z) (j : Fin 4) (h : Small (t j) (z j)) :
    ∑ i, value (t i) (z i) = -1 := by
  have c := a.cp j
  rw [h.1,h.2] at c
  have b := rigid a j (1/400) (by rw [h.1,h.2]; linarith)
  have e : ∑ i ∈ univ.erase j, value (t i) (z i) =
      ∑ i ∈ univ.erase j, (t i - 3/250000*t i) := by
    apply sum_congr rfl
    intro i hi
    rw [show z i = t i/400 by linarith [b i hi],inner_value (a.tp i)]
  have s := add_sum_erase univ t (mem_univ j)
  rw [a.ts,h.1] at s
  rw [← add_sum_erase _ _ (mem_univ j),e,sum_sub_distrib,← mul_sum,value,if_pos h]
  linarith

lemma large_sum (a : Table x t z) (j : Fin 4) (h : Large (t j) (z j)) :
    |∑ i, value (t i) (z i)| ≤ 1 := by
  have c := a.cp j
  rw [h.1,h.2] at c
  have b := rigid a j (-1) (by rw [h.1,h.2]; linarith)
  have e : ∑ i ∈ univ.erase j, value (t i) (z i) =
      ∑ i ∈ univ.erase j, (t i + bonus (t i)*(1/25)) := by
    apply sum_congr rfl
    intro i hi
    rw [b i hi,neg_one_mul,outer_value (a.tp i)]
    ring
  have lo := sum_le_sum (s := univ.erase j) (f := fun i => 13/5*t i-13/30)
    (g := fun i => bonus (t i)) (fun i _ => le_min (by dsimp; nlinarith [sq_nonneg (t i-1/3)])
      (by dsimp; linarith))
  have up := sum_le_sum (s := univ.erase j) (f := fun i => bonus (t i))
    (g := fun i => 13/5*t i) (fun i _ => min_le_right _ _)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_erase_of_mem (mem_univ j),
    card_univ,Fintype.card_fin,nsmul_eq_mul] at lo
  norm_num at lo
  rw [← mul_sum] at up
  have s := add_sum_erase univ t (mem_univ j)
  rw [a.ts,h.1] at s
  rw [← add_sum_erase _ _ (mem_univ j),e,sum_add_distrib,← sum_mul,h.1,h.2]
  norm_num [value,Small,Large]
  simp at up s
  rw [abs_le]
  constructor <;> linarith

theorem compensation (a : Table x t z) : |∑ i, value (t i) (z i)| ≤ 1 := by
  by_cases p : ∃ i, Small (t i) (z i)
  · obtain ⟨j,h⟩ := p
    rw [small_sum a j h]; norm_num
  by_cases q : ∃ i, Small (t i) (-z i)
  · obtain ⟨j,h⟩ := q
    have e := small_sum a.flip j h
    simp only [value_neg,sum_neg_distrib] at e
    rw [abs_le]; constructor <;> linarith
  by_cases u : ∃ i, Large (t i) (z i)
  · obtain ⟨j,h⟩ := u
    exact large_sum a j h
  by_cases v : ∃ i, Large (t i) (-z i)
  · obtain ⟨j,h⟩ := v
    simpa only [value_neg,sum_neg_distrib,abs_neg] using large_sum a.flip j h
  push_neg at p q u v
  have e (i) : value (t i) (z i) = ordinary (t i) (z i) := by
    simp only [value,if_neg (p i),if_neg (q i),if_neg (u i),if_neg (v i)]
  simp_rw [e]
  have l := ordinary_upper a.flip
  simp only [ordinary_neg,sum_neg_distrib] at l
  exact abs_le.mpr ⟨by linarith,ordinary_upper a⟩
