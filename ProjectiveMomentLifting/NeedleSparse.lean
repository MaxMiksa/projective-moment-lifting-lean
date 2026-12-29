import ProjectiveMomentLifting.NeedleCurve

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Kernels ProjectiveModel Grouped Haar Selection
open Filter Topology
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
open Polynomial in
theorem needle_roots (x : X) {y : E} (hy : ‖y‖ = 1) :
    ∃ A : Finset ℕ, A.card ≤ p.d ∧
      ∀ k, ip y (needle b c x k).val = 0 → k ∈ A := by
  classical
  let w := needleBasis b c x
  let r := (poly w y).roots.toFinset
  have hi : Function.Injective (parameter 𝕜) := parameter_injective
  let s := r.preimage (parameter 𝕜) hi.injOn
  refine ⟨s,?_,?_⟩
  · rw [← Finset.card_image_of_injective s hi]
    refine (card_le_degree_of_subset_roots (p := poly w y) ?_).trans ?_
    · intro z hz
      obtain ⟨i,his,rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mp (Finset.mem_preimage.mp his)
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact i.isLt.le)
  intro k hk
  have hn : ip y (needleUnit b c x k) = 0 := by
    apply norm_eq_zero.mp
    rw [norm_inner_symm,← needle_pair,norm_inner_symm,hk,norm_zero]
  rw [needleUnit,inner_smul_right] at hn
  have he := (mul_eq_zero.mp hn).resolve_left
    (inv_ne_zero (by simp [pencil_ne b c x k]))
  apply Finset.mem_preimage.mpr
  apply Multiset.mem_toFinset.mpr
  rw [mem_roots (nonzero w hy),IsRoot.def]
  simp only [poly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  simp only [pencil,inner_sum,inner_smul_right] at he
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans he

theorem needle_hits (x : X) (y : Y) :
    ∃ A : Finset ℕ, A.card ≤ p.d * p.d ∧ ∀ k : ℕ,
      (∃ j : Fin p.d, height 𝕜 (needle b c x k).val (ray c j y).val = 0) → k ∈ A := by
  classical
  choose s hcard hs using fun j : Fin p.d => needle_roots b c x (unit c (ray c j y))
  refine ⟨Finset.univ.biUnion s,Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun i _ => hcard i)).trans_eq (by simp)),?_⟩
  rintro k ⟨j,hj⟩
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hs j k ?_⟩
  rw [height,norm_inner_symm] at hj
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

theorem needle_avoid (x y : X) :
    ∀ᶠ k in atTop, height 𝕜 (needle b c x k).val y.val ≠ 0 ∧
      height 𝕜 (needle b c x k).val y.val ≠ 1 := by
  classical
  let j := firstSlot p
  let w := needleBasis b c y
  have hw : w j = y.val := needleBasis_first b c y
  choose s hcard hs using fun i => needle_roots b c x (w.norm_eq_one i)
  obtain ⟨m,hm⟩ := (Finset.univ.biUnion s).bddAbove
  filter_upwards [eventually_gt_atTop m] with k hk
  let z := needle b c x k
  have hn (l) : ip (w l) z.val ≠ 0 := fun h =>
    (not_le.mpr hk) (hm (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hs l k h⟩))
  let t (l) := ‖ip (w l) z.val‖^2
  have ht : ∑ l, t l = 1 := by unfold t; rw [w.sum_sq_norm_inner,unit,one_pow]
  have hpos (l) : 0 < t l := pow_pos (norm_pos_iff.mpr (hn l)) _
  have eh : height 𝕜 z.val y.val = t j := by rw [height,norm_inner_symm]; simp only [t,hw]
  rw [show needle b c x k = z from rfl,eh]
  refine ⟨(hpos j).ne',?_⟩
  intro eq
  haveI : Nontrivial (Fin p.d) := Fin.nontrivial_iff_two_le.mpr (by have := p.valid;omega)
  obtain ⟨l,hl⟩ := exists_ne j
  exact (hpos l).ne' ((spike_sum (valid p) t (fun i => (hpos i).le) ht j eq).2 l hl)

end ProjectiveMomentLifting.Moving
