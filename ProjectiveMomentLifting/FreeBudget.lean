import ProjectiveMomentLifting.FreeSplit

/-! Scalar compensation inequalities and the cost of the free coordinates. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

def bonus (t : ℝ) := min (39/10*t^2) (13/5*t)

lemma pair_budget {I B L h K : ℝ} (hi : 0 ≤ I) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hs : I+B+L ≤ 1) (he : B-I/400-L ≤ h)
    (hk : -65/2*h^2 ≤ K ∧ (0 ≤ h → 17/4*h^2 ≤ K)) :
    39/10*B^2-3/10000*I ≤ K + 49*L := by
  have il : I^2 ≤ I := by nlinarith
  have ll : L^2 ≤ L := by nlinarith
  have bl : B*L ≤ L := by nlinarith
  have ix : I*L ≤ L := by nlinarith
  rcases le_total h 0 with a|a
  · have h1 : h^2 ≤ (I/400+L)^2 := by nlinarith
    have h2 : B^2 ≤ (I/400+L)^2 := by nlinarith
    linarith only [h1,h2,hk.1,il,ll,ix,hi,hl]
  · by_cases e : B ≤ I/400+L
    · have h2 : B^2 ≤ (I/400+L)^2 := by nlinarith
      linarith only [h2,hk.2 a,sq_nonneg h,il,ll,ix,hi,hl]
    · have h2 : (B-I/400-L)^2 ≤ h^2 := by nlinarith
      linarith only [h2,hk.2 a,il,bl,mul_nonneg hi hl,ll,hl,sq_nonneg L,
        sq_nonneg (B-17/560*I),sq_nonneg I]

lemma triple_budget {t K : ℝ} (ht : 0 ≤ t)
    (hk : 25*(1-t)+13/2*(t^2/3) ≤ K) (hk' : t^2+13/2*(t^2/3) ≤ K) :
    bonus t ≤ K := by
  apply le_trans (min_le_right _ _)
  by_cases h : t ≤ 5/6
  · nlinarith
  · nlinarith

lemma square_sum {ι : Type} (s : Finset ι) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, (b i)^2 ≤ (∑ i ∈ s, b i)^2 := by
  rw [sq, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hb j) hi) (hb i)

lemma cross_budget (s : Finset (Fin 4)) (x t z : Fin 4 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ht : ∀ i, 0 ≤ t i)
    (hc : ∀ i, z i ^ 2 ≤ 25*x i*t i) (hs : ∑ i, x i = 1) :
    (∑ i ∈ s, |z i|)^2 ≤ 25 * ∑ i ∈ s, t i := by
  have a : ∑ i ∈ s, x i ≤ 1 := (sum_le_sum_of_subset_of_nonneg
    (subset_univ s) (fun i _ _ => hx i)).trans_eq hs
  let Z := ∑ i ∈ s, |z i|
  have l (i) : 2*Z*|z i| ≤ Z^2*x i + 25*t i := by
    by_cases e : x i = 0
    · have : z i = 0 := by have := hc i; rw [e] at this; nlinarith
      rw [this,abs_zero,e]
      linarith [ht i]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (hx i) (Ne.symm e))
    nlinarith only [sq_nonneg (Z*x i-|z i|),sq_abs (z i),hc i]
  have b := sum_le_sum (s := s) fun i _ => l i
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at b
  change 2*Z*Z ≤ _ at b
  change Z^2 ≤ _
  nlinarith only [b,mul_le_mul_of_nonneg_left a (sq_nonneg Z)]
