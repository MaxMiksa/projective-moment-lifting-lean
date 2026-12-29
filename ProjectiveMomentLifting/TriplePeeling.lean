import ProjectiveMomentLifting.TripleNearest
import ProjectiveMomentLifting.TripleExtract

namespace ProjectiveMomentLifting.Triple
open Finset
open scoped InnerProductSpace
variable {ι : Type*} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : ι → V} {t : ι → ι → ℝ} {e : ι → ℝ} {L : ℝ}

set_option maxHeartbeats 1000000

/-- The remaining mass is the only scalar state required. Removing a
triple of mass three times the step size increases the norm of the
centered moment by at most that mass divided by the square root of six.
Once a point has disappeared, eight slots allow a strictly larger energy. -/
theorem peel (ip : ∀ i j, ⟪P i,P j⟫_ℝ = t i j - 1/3)
    (ht : ∀ i j, 0 ≤ t i j) (hd : ∀ i, t i i = 1)
    (he : ∀ i, 0 ≤ e i) (hl : 0 ≤ L)
    (cost : ∀ i j k, t i j + t j k + t i k ≤ 3/4 → L ≤ e i + e j + e k)
    (n : ℕ) (s : Finset ι) (w : ι → ℝ) (sn : s.card ≤ n)
    (hn : s.card ≤ 8 ∨ (s.card ≤ 9 ∧ ∑ x ∈ s, w x = 1))
    (hw : ∀ i ∈ s, 0 < w i)
    (h : ‖∑ x ∈ s, w x • P x‖ ≤ (1 - ∑ x ∈ s, w x) * Real.sqrt (1/6)) :
    ((∑ x ∈ s, w x)-5/6)*L ≤ 3 * ∑ x ∈ s, w x * e x := by
  induction n generalizing s w with
  | zero =>
    have hs := card_eq_zero.mp (Nat.eq_zero_of_le_zero sn)
    simp [hs]
    linarith
  | succ n ih =>
    let m := ∑ x ∈ s, w x
    by_cases hm : m ≤ 5/6
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hl).trans
        (mul_nonneg (by norm_num) (sum_nonneg fun x hx => mul_nonneg (hw x hx).le (he x)))
    have mp : 0 < m := by linarith
    have cm : s.centerMass w P = m⁻¹ • ∑ x ∈ s, w x • P x := rfl
    have sel : ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, t i j + t j k + t i k ≤ 3/4 := by
      rcases hn with hn|⟨hn,eq⟩
      · apply nearest P ip ht hd (a := 1/8) (by norm_num) le_rfl
          (by have hn' : (s.card:ℝ) ≤ 8 := by exact_mod_cast hn
              linarith) (fun i hi => (hw i hi).le) mp
        have le : ‖s.centerMass w P‖ ≤ Real.sqrt (1/6)/5 := by
          rw [cm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr mp.le),inv_mul_le_iff₀ mp]
          apply h.trans
          change (1-m)*_ ≤ _
          nlinarith [mul_nonneg (show 0 ≤ m-5/6 by linarith) (Real.sqrt_nonneg (1/6))]
        nlinarith [norm_nonneg (s.centerMass w P),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/6)]
      · apply nearest P ip ht hd (a := 1/9) (by norm_num) (by norm_num)
          (by have hn' : (s.card:ℝ) ≤ 9 := by exact_mod_cast hn
              linarith) (fun i hi => (hw i hi).le) mp
        rw [eq,sub_self,zero_mul] at h
        have h := norm_eq_zero.mp (h.antisymm (norm_nonneg _))
        rw [cm,h,smul_zero,norm_zero]
        norm_num
    obtain ⟨i,hi,j,hj,k,hk,g⟩ := sel
    have ij : i ≠ j := by rintro rfl; rw [hd] at g; linarith [ht i k]
    have ik : i ≠ k := by rintro rfl; rw [hd] at g; linarith [ht i j,ht j i]
    have jk : j ≠ k := by rintro rfl; rw [hd] at g; linarith [ht i j]
    obtain ⟨d,u,q,hp,hu,hq,eq⟩ := remove hw hi hj hk ij ik jk
    have mass := eq (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at mass
    have val := eq e
    simp only [smul_eq_mul] at val
    have small : u.card ≤ 8 := by omega
    have res : ‖∑ x ∈ u, q x • P x‖ ≤ (1-∑ x ∈ u, q x)*Real.sqrt (1/6) := by
      rw [eq P,mass]
      apply (norm_sub_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg hp.le]
      linarith only [h,mul_le_mul_of_nonneg_left (tripleNorm ip hd g) hp.le]
    have z := ih u q (by omega) (Or.inl small) hq res
    rw [mass,val] at z
    linarith only [z,mul_le_mul_of_nonneg_left (cost i j k g) hp.le]

theorem discount (ip : ∀ i j, ⟪P i,P j⟫_ℝ = t i j - 1/3)
    (ht : ∀ i j, 0 ≤ t i j) (hd : ∀ i, t i i = 1)
    (he : ∀ i, 0 ≤ e i)
    (cost : ∀ i j k, t i j + t j k + t i k ≤ 3/4 → L ≤ e i + e j + e k)
    (s : Finset ι) (w : ι → ℝ) (sn : s.card ≤ 9)
    (hw : ∀ i ∈ s, 0 < w i) (hm : ∑ x ∈ s, w x = 1)
    (h : ∑ x ∈ s, w x • P x = 0) :
    L ≤ 18 * ∑ x ∈ s, w x * e x := by
  rcases le_total L 0 with hl|hl
  · exact hl.trans (mul_nonneg (by norm_num) (sum_nonneg fun x hx =>
      mul_nonneg (hw x hx).le (he x)))
  have z := peel ip ht hd he hl cost 9 s w sn (Or.inr ⟨sn,hm⟩) hw (by rw [hm,h];simp)
  rw [hm] at z
  linarith

end ProjectiveMomentLifting.Triple
