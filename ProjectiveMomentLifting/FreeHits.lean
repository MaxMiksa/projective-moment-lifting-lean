import ProjectiveMomentLifting.FreeBudget

/-! Payments for the four signed slopes. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

/-- We test the real cross term alone. This includes the projected slope
rays but also allows additional hits; the payment bounds need only this test. -/
def Hit (t z : ℝ) : Prop := z = t/400 ∨ z = -t ∨ z = -(t/400) ∨ z = t

instance hitDec (t z : ℝ) : Decidable (Hit t z) := by unfold Hit; infer_instance

def innerMass (t z : ℝ) := if z = t/400 then t else 0
def outerMass (t z : ℝ) := if z = -t then t else 0
def loss (t z : ℝ) := t-innerMass t z-outerMass t z

def payment (t z : ℝ) :=
  if z = t/400 then t - 3/250000*t
  else if z = -t then t + bonus t/25 else 0

def ordinary (t z : ℝ) :=
  if Hit t z then payment t z - payment t (-z) else -(13/50)*F z

lemma ordinary_neg (t z : ℝ) : ordinary t (-z) = -ordinary t z := by
  have e : Hit t (-z) ↔ Hit t z := by
    unfold Hit
    constructor <;> rintro (h|h|h|h) <;> first | left; linarith | right; left; linarith | right; right; left; linarith | right; right; right; linarith
  simp only [ordinary,e,neg_neg,F]
  split <;> ring

lemma bonus_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bonus t :=
  le_min (by nlinarith) (by linarith)

lemma hit_est {t z : ℝ} (ht : 0 ≤ t) (hh : Hit t z) :
    0 ≤ innerMass t z ∧ 0 ≤ outerMass t z ∧ 0 ≤ loss t z ∧
    outerMass t z-innerMass t z/400-loss t z ≤ -z ∧ -z ≤ t ∧
    ordinary t z ≤ t - 99/50*loss t z +
      (39/10*(outerMass t z)^2-3/10000*innerMass t z)/25 := by
  rw [ordinary,if_pos hh]
  have hn := bonus_nonneg ht
  have hu : bonus t ≤ 39/10*t^2 := min_le_left _ _
  by_cases e : t = 0
  · subst t
    simp [Hit] at hh
    subst z
    norm_num [loss,outerMass,innerMass,payment,bonus]
  have tp : 0 < t := lt_of_le_of_ne ht (Ne.symm e)
  rcases hh with h|h|h|h <;> subst z <;>
    simp only [loss,outerMass,innerMass,payment,neg_neg,if_true] <;>
    split_ifs <;> try (exfalso; linarith)
  all_goals repeat' apply And.intro
  all_goals linarith

lemma hit_single {t z K : ℝ} (ht : 0 ≤ t) (hh : Hit t z) (hz : 0 ≤ -z)
    (hk : 25*(1-t)+13/2*((-z)^2/3) ≤ K) (hk' : (-z)^2+13/2*((-z)^2/3) ≤ K) :
    ordinary t z ≤ t + K/25 := by
  have nn : 0 ≤ K := by nlinarith
  have hu : bonus t ≤ 13/5*t := min_le_right _ _
  rw [ordinary,if_pos hh]
  rcases hh with h|h|h|h
  · have : t = 0 := by linarith
    subst t
    subst z
    norm_num [ordinary,Hit,payment]
    linarith
  · subst z
    simp only [neg_neg] at hk hk'
    have b := triple_budget ht hk hk'
    have hn := bonus_nonneg ht
    simp only [ordinary,Hit,payment,neg_neg]
    split_ifs <;> linarith
  · subst z
    have hn := bonus_nonneg ht
    simp only [ordinary,Hit,payment,neg_neg]
    split_ifs <;> linarith
  · have : t = 0 := by linarith
    subst t
    subst z
    norm_num [ordinary,Hit,payment]
    linarith
