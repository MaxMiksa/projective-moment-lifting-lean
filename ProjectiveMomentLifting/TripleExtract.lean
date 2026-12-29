import ProjectiveMomentLifting.TripleSlots
import Mathlib.Analysis.Convex.Combination

namespace ProjectiveMomentLifting.Triple
open Finset
open scoped InnerProductSpace
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

universe u

theorem remove {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    {i j k : ι} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ (d : ℝ) (u : Finset ι) (q : ι → ℝ), 0 < d ∧ u.card < s.card ∧
    (∀ x ∈ u, 0 < q x) ∧
    ∀ {W : Type u} [AddCommGroup W] [Module ℝ W] (f : ι → W),
      ∑ x ∈ u, q x • f x = (∑ x ∈ s, w x • f x) - d • (f i + f j + f k) := by
  classical
  let r : Finset ι := {i,j,k}
  have sub : r ⊆ s := by
    intro x hx
    simp [r] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  obtain ⟨a,ha,le⟩ := exists_min_image r w (by simp [r])
  let q := fun x => w x - if x ∈ r then w a else 0
  let u := s.filter (fun x => 0 < q x)
  have us : u ⊆ s := filter_subset _ _
  have hq (x) (hx : x ∈ s) : 0 ≤ q x := by
    unfold q
    split
    · exact sub_nonneg.mpr (le _ ‹_›)
    · simpa using (hw x hx).le
  have au : a ∉ u := by simp [u,q,ha]
  refine ⟨w a,u,q,hw a (sub ha),card_lt_card ⟨us,fun h => au (h (sub ha))⟩,
    fun x hx => (mem_filter.mp hx).2,?_⟩
  intro W _ _ f
  have zz (x) (hx : x ∈ s) (h : x ∉ u) : q x • f x = 0 := by
    have e : q x = 0 := (hq x hx).antisymm' (le_of_not_gt fun he => h (mem_filter.mpr ⟨hx,he⟩))
    rw [e,zero_smul]
  rw [sum_subset us zz]
  simp only [q,sub_smul,ite_smul,zero_smul,sum_sub_distrib,← sum_filter,
    show s.filter (fun x => x ∈ r) = r by ext x; simp [and_iff_right_of_imp (@sub x)]]
  simp [r,ij,ik,jk,smul_add,add_assoc]

theorem tripleNorm {P : ι → V} {t : ι → ι → ℝ}
    (ip : ∀ i j, ⟪P i,P j⟫_ℝ = t i j - 1/3) (hd : ∀ i, t i i = 1)
    {i j k : ι} (h : t i j + t j k + t i k ≤ 3/4) :
    ‖P i + P j + P k‖ ≤ 3 * Real.sqrt (1/6) := by
  have e : ‖P i + P j + P k‖^2 ≤ 9*(1/6) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,ip,hd]
    linarith [ip i j,ip j i,ip i k,ip k i,ip j k,ip k j,
      real_inner_comm (P i) (P j),real_inner_comm (P i) (P k),real_inner_comm (P j) (P k)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/6),Real.sqrt_nonneg (1/6)]

end ProjectiveMomentLifting.Triple
