import ProjectiveMomentLifting.TripleSelection
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection

namespace ProjectiveMomentLifting.Triple
open Finset
open scoped InnerProductSpace
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 900000
/-- Reweight on the same support by minimizing the norm of the centered
moment. The supporting hyperplane at the nearest point gives a constant
overlap row on the positive support, with no increase in energy. -/
theorem nearest {s : Finset ι} {w : ι → ℝ} {t : ι → ι → ℝ} {a : ℝ}
    (P : ι → V) (ip : ∀ i j, ⟪P i,P j⟫_ℝ = t i j - 1/3)
    (ht : ∀ i j, 0 ≤ t i j) (hd : ∀ i, t i i = 1)
    (ha : 0 ≤ a) (hu : a ≤ 1/8) (hn : s.card*a ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < ∑ i ∈ s, w i)
    (he : ‖s.centerMass w P‖^2 + 1/3 ≤ 1/4 + 3*a/4) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, t i j + t j k + t i k ≤ 3/4 := by
  classical
  let u := s.image P
  let K := convexHull ℝ (↑u : Set V)
  have mem : s.centerMass w P ∈ K := s.centerMass_mem_convexHull hw hm
    (fun i hi => mem_image_of_mem P hi)
  have cv : Convex ℝ K := convex_convexHull _ _
  obtain ⟨v,hv,eq⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_,mem⟩
    (u.finite_toSet.isCompact_convexHull.isComplete) cv 0
  have le : ‖v‖ ≤ ‖s.centerMass w P‖ := by
    have h := eq.trans_le (ciInf_le ⟨0,by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩ (⟨_,mem⟩ : K))
    simpa using h
  have low (x) (hx : x ∈ u) : ‖v‖^2 ≤ ⟪v,x⟫_ℝ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero cv hv).mp eq x
      (subset_convexHull ℝ _ hx)
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h
    linarith
  obtain ⟨q,hq,mq,eq'⟩ := Finset.mem_convexHull.mp hv
  rw [centerMass_eq_of_sum_1 _ _ mq] at eq'
  have row : ∀ x ∈ u, q x * ‖v‖^2 = q x * ⟪v,x⟫_ℝ := by
    apply (sum_eq_sum_iff_of_le (fun x hx =>
      mul_le_mul_of_nonneg_left (low x hx) (hq x hx))).mp
    rw [← sum_mul,mq,one_mul,← real_inner_self_eq_norm_sq]
    have e := congrArg (fun y => ⟪v,y⟫_ℝ) eq'
    simpa only [inner_sum,real_inner_smul_right,id_eq] using e.symm
  let d := u.filter (fun x => 0 < q x)
  have du : d ⊆ u := filter_subset _ _
  have dp (x) (hx : x ∈ d) := (mem_filter.mp hx).2
  have dz (x) (hx : x ∈ u) (h : x ∉ d) : q x = 0 :=
    (hq x hx).antisymm' (le_of_not_gt (fun e => h (mem_filter.mpr ⟨hx,e⟩)))
  have dm : ∑ x ∈ d, q x = 1 := (sum_subset du dz).trans mq
  have dv : ∑ x ∈ d, q x • x = v := by
    rw [sum_subset du (fun x hx h => by rw [dz x hx h,zero_smul])]
    exact eq'
  have sn : s.Nonempty := nonempty_iff_ne_empty.mpr (by intro e; simp [e] at hm)
  have ex : ∀ x : V, ∃ i ∈ s, x ∈ u → P i = x := by
    intro x
    by_cases h : x ∈ u
    · obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact ⟨i,hi,fun _ => e⟩
    exact ⟨sn.choose,sn.choose_spec,fun e => (h e).elim⟩
  choose f hf ef using ex
  have size : d.card*a ≤ 1 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card du).trans card_image_le)) ha).trans hn
  have sym (x y) : t (f x) (f y) = t (f y) (f x) := by
    linarith [ip (f x) (f y),ip (f y) (f x),real_inner_comm (P (f x)) (P (f y))]
  have rr (x) (hx : x ∈ d) : ∑ y ∈ d, q y * t (f x) (f y) = ‖v‖^2 + 1/3 := by
    have e := mul_left_cancel₀ (dp x hx).ne' (row x (du hx))
    have h : ⟪x,v⟫_ℝ = ‖v‖^2 := (real_inner_comm _ _).trans e.symm
    conv_lhs =>
      arg 2
      ext y
      rw [show t (f x) (f y) = ⟪P (f x),P (f y)⟫_ℝ + 1/3 by rw [ip];ring,mul_add]
    rw [sum_add_distrib,← sum_mul,dm,one_mul,← h]
    congr 1
    conv_rhs => rw [← dv,inner_sum]
    apply sum_congr rfl
    intro y hy
    rw [ef x (du hx),ef y (du hy),real_inner_smul_right]
  obtain ⟨x,_,y,_,z,_,e⟩ := select ha hu size
    (show ‖v‖^2 + 1/3 ≤ 1/4+3*a/4 by nlinarith [norm_nonneg v]) dp dm
    (fun x y => ht (f x) (f y)) sym (fun x => hd (f x)) rr
  exact ⟨f x,hf x,f y,hf y,f z,hf z,e⟩

end ProjectiveMomentLifting.Triple
