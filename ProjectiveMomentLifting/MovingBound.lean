import ProjectiveMomentLifting.Moving
import ProjectiveMomentLifting.MovingComparison

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Kernels Selection Filter Topology
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

theorem total_bound {n : ℕ} (f : Fin n → F X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, ∑ i, |value (f i) x| ≤ C) : ‖∑ i, f i‖ ≤ C := by
  apply uniform_bound _ hc
  intro x
  change ‖(tests X).eval x _‖ ≤ _
  rw [map_sum,Real.norm_eq_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (h x)

theorem eval_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : Dual V) (x : V) : J x ≤ ‖J‖*‖x‖ :=
  (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (J.le_opNorm x))

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem obstruction {v : I → F X} {S : F X →ₗ[ℝ] F Y} {B D C : ℝ}
    (sel : selection (momentSpace v) S B) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (x : ℕ → X) (f : ℕ → F X)
    (hf : ∀ i, ‖f i‖ ≤ 4) (hx : ∀ i, value (f i) (x i) = D)
    (hg : ∀ i y, |value (S (f i)) y| ≤ 1)
    (hu : ∀ {n : ℕ} (k : Fin n → ℕ), Function.Injective k →
      (∀ z, ∑ i, |value (f (k i)) z| ≤ C) ∧ (∀ y, ∑ i, |value (S (f (k i))) y| ≤ C)) :
    D ≤ B := by
  obtain ⟨R,hR⟩ := sel
  obtain ⟨c,L,φ,hφ,hcφ,hmem⟩ := clustered v x
  let σ (i) : lawspace (momentSpace v) := ⟨_,hmem i⟩
  let J (i) : Dual (F Y) := (R (σ i)).val
  by_contra! hbad
  let ε := (D-B)/(2*(4+B))
  have hp : 0 < ε := div_pos (by linarith) (by linarith)
  have he : (4+B)*ε = (D-B)/2 := by
    unfold ε
    field_simp <;> ring
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hcφ ε hp)
  let M := B*(1+ε+‖L.val‖)
  have hd : 0 < D-4*ε-B*(1+ε) := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((M*C+‖L.val‖*C)/(D-4*ε-B*(1+ε)))
  rw [div_lt_iff₀ hd] at hn
  have hm' : 0 ≤ M := by unfold M;positivity
  have hn' : 0 < n := by
    by_contra! hn'
    have : n = 0 := by omega
    rw [this,Nat.cast_zero,zero_mul] at hn
    exact (not_lt_of_ge (by positivity)) hn
  let k (i : Fin n) := φ (m+i.val)
  have hk : Function.Injective k := fun i j hij =>
    Fin.ext (Nat.add_left_cancel (hφ.injective hij))
  have hnear (i) : ‖(c (k i)).val - L.val‖ ≤ ε := by
    have e := (hm (m+i.val) (Nat.le_add_right _ _)).le
    rw [dist_eq_norm] at e
    exact e
  have hj (i) : ‖J (k i)‖ ≤ M := by
    apply (hR (σ (k i))).1.trans
    apply mul_le_mul_of_nonneg_left _ hb
    change ‖(atom (x (k i))).val-(c (k i)).val‖ ≤ _
    have h := norm_add_le ((c (k i)).val-L.val) L.val
    rw [sub_add_cancel] at h
    exact (norm_sub_le _ _).trans (by linarith [hnear i,atom_bound (x (k i))])
  have pair (i j) : ‖J (k i)-J (k j)‖ ≤ 2*(B*(1+ε)) := by
    have h := (hR (σ (k i)-σ (k j))).1
    let R' : lawspace (momentSpace v) →ₗ[ℝ] lawspace (constants Y) := R
    have hs : R (σ (k i)-σ (k j)) = (R' (σ (k i)) - R' (σ (k j))) :=
      map_sub R' _ _
    rw [hs] at h
    apply h.trans
    rw [show 2*(B*(1+ε)) = B*(2+2*ε) by ring]
    apply mul_le_mul_of_nonneg_left _ hb
    let a (i) := (atom (x (k i))).val
    let l (i) := (c (k i)).val
    change ‖a i-l i-(a j-l j)‖ ≤ _
    rw [sub_sub_sub_comm,← sub_sub_sub_cancel_right (l i) (l j) L.val]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
      (by unfold a l; linarith [atom_bound (x (k i)),atom_bound (x (k j)),hnear i,hnear j]))
  have cmp := compare hn' (fun i => S (f (k i))) (fun i => hg _) hc (hu k hk).2
    (fun i => J (k i)) hj pair
  have hi (i : Fin n) : D-4*ε ≤ J (k i) (S (f (k i))) + L.val (f (k i)) := by
    have ht := (eval_le ((c (k i)).val-L.val) (f (k i))).trans
      (mul_le_mul (hnear i) (hf _) (norm_nonneg _) hp.le)
    rw [ContinuousLinearMap.sub_apply] at ht
    change _ ≤ (R (σ (k i))).val _ + _
    rw [(hR (σ (k i))).2.2]
    change _ ≤ value (f (k i)) (x (k i)) - (c (k i)).val _ + _
    rw [hx]
    linarith
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib,← map_sum] at ht
  have hl := (eval_le L.val _).trans (mul_le_mul_of_nonneg_left
    (total_bound (fun i => f (k i)) hc (hu k hk).1) (norm_nonneg _))
  linarith only [cmp,ht,hn,hl]

end ProjectiveMomentLifting.Moving
