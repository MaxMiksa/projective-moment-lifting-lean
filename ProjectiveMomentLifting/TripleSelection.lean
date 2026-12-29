import ProjectiveMomentLifting.TripleSlots

namespace ProjectiveMomentLifting.Triple
open Finset
variable {ι : Type*}

/-- The tangent at the uniform weight majorizes the cubic contribution
of a single index. Its slope is nonpositive, allowing empty slots. -/
private theorem tangent {a r w : ℝ} (_ha : 0 ≤ a) (hu : a ≤ 1/8)
    (hr : r ≤ 1/4+3*a/4) (hw : 0 ≤ w) (he : w ≤ r) :
    w*(r-1/4-(1/4+2*r)*w+3/2*w^2) ≤ a*(3/2*a-3/4)*(w-a) := by
  have h := mul_nonneg (mul_nonneg hw (show 0 ≤ 1-2*w by linarith)) (sub_nonneg.mpr hr)
  have k := mul_nonneg (sq_nonneg (w-a)) (show 0 ≤ 3/4-3/2*a-3/2*w by linarith)
  linarith

set_option maxHeartbeats 900000
/-- Sample three distinct indices with weights proportional to the product
of their masses. If every triple fails, summing the strict excess over the
third index makes every symmetrized pair contribution positive. Summing
the directed contributions instead gives the cubic controlled above. -/
theorem select {s : Finset ι} {w : ι → ℝ} {t : ι → ι → ℝ} {a r : ℝ}
    (ha : 0 ≤ a) (hu : a ≤ 1/8) (hn : s.card*a ≤ 1)
    (hr : r ≤ 1/4+3*a/4) (hw : ∀ i ∈ s, 0 < w i) (hm : ∑ i ∈ s, w i = 1)
    (ht : ∀ i j, 0 ≤ t i j) (hs : ∀ i j, t i j = t j i) (hd : ∀ i, t i i = 1)
    (he : ∀ i ∈ s, ∑ j ∈ s, w j * t i j = r) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, t i j + t j k + t i k ≤ 3/4 := by
  classical
  have bound (i) (hi : i ∈ s) : w i ≤ r := by
    have e := single_le_sum (f := fun j => w j*t i j)
      (fun j hj => mul_nonneg (hw j hj).le (ht _ _)) hi
    dsimp only at e
    rwa [hd,mul_one,he i hi] at e
  let p := fun i j => w i * (w j * (t i j*(1-4*w i)+(2*r-3/4-w i/2)))
  have pos (u : Finset ι) (h : 0 < ∑ i ∈ u, w i) : u.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h'
    simp [h'] at h
  have sn := pos s (by rw [hm];norm_num)
  apply Classical.byContradiction
  intro no
  have bad (i) (hi : i ∈ s) (j) (hj : j ∈ s) (k) (hk : k ∈ s) : 3/4 < t i j + t j k + t i k :=
    lt_of_not_ge fun h => no ⟨i,hi,j,hj,k,hk,h⟩
  have hp (i) (hi : i ∈ s) (j) (hj : j ∈ s) (ij : i ≠ j) : 0 < p i j + p j i := by
    let u := (s.erase i).erase j
    have hj' := mem_erase.mpr ⟨ij.symm,hj⟩
    have split (f : ι → ℝ) : ∑ k ∈ u, f k = (∑ k ∈ s, f k) - f i - f j := by
      unfold u
      rw [sum_erase_eq_sub hj',sum_erase_eq_sub hi]
    have su := pos u (by rw [split,hm]; linarith [bound i hi,bound j hj])
    have h := sum_pos (f := fun k => w k * (t i j-3/4) + w k*t j k + w k*t i k)
      (s := u) (fun k hk => by
        have hk' := mem_of_mem_erase (mem_of_mem_erase hk)
        nlinarith [mul_pos (hw k hk') (sub_pos.mpr (bad i hi j hj k hk'))]) su
    rw [split,sum_add_distrib,sum_add_distrib,← sum_mul,hm,he j hj,he i hi,hd,hd,hs j i] at h
    unfold p
    rw [hs j i]
    linarith only [mul_pos (mul_pos (hw i hi) (hw j hj)) h]
  have row (i) (hi : i ∈ s) : 0 < ∑ j ∈ s.erase i, (p i j + p j i) := by
    apply sum_pos (fun j hj => hp i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
    apply pos
    rw [sum_erase_eq_sub hi,hm]
    linarith [bound i hi]
  have H := sum_pos row sn
  simp_rw [fun i => show (∑ j ∈ s.erase i, (p i j + p j i)) =
      (∑ j ∈ s.erase i, p i j) + ∑ j ∈ s.erase i, p j i from sum_add_distrib] at H
  rw [sum_add_distrib] at H
  have swap : (∑ i ∈ s, ∑ j ∈ s.erase i, p j i) = ∑ i ∈ s, ∑ j ∈ s.erase i, p i j := by
    calc
      _ = ∑ i ∈ s, ((∑ j ∈ s, p j i) - p i i) := sum_congr rfl fun i hi => sum_erase_eq_sub hi
      _ = ∑ i ∈ s, ((∑ j ∈ s, p i j) - p i i) := by rw [sum_sub_distrib,sum_sub_distrib,sum_comm]
      _ = _ := sum_congr rfl fun i hi => (sum_erase_eq_sub hi).symm
  rw [swap] at H
  have le : (∑ i ∈ s, ∑ j ∈ s.erase i, p i j) ≤
      ∑ i ∈ s, 3*(a*(3/2*a-3/4))*(w i-a) := by
    apply sum_le_sum
    intro i hi
    rw [sum_erase_eq_sub hi]
    unfold p
    rw [← mul_sum]
    simp only [mul_add,← mul_assoc, sum_add_distrib,← sum_mul,hm,he i hi,hd]
    linarith only [tangent ha hu hr (hw i hi).le (bound i hi)]
  rw [← mul_sum,sum_sub_distrib,hm,sum_const,nsmul_eq_mul] at le
  have e := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 3)
      (mul_nonpos_of_nonneg_of_nonpos ha (show 3/2*a-3/4 ≤ 0 by linarith))) (sub_nonneg.mpr hn)
  linarith

end ProjectiveMomentLifting.Triple
