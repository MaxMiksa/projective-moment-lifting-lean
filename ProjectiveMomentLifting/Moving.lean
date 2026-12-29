import ProjectiveMomentLifting.Kernels
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A quantitative obstruction on moving atoms. There is no measurability
assumption on a family of images of point masses. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Selection CountableLift Filter Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Dual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def lawspace (Q : Submodule ℝ (F X)) : Submodule ℝ (Dual (F X)) := measures Q

def atom (x : X) : lawspace (⊥ : Submodule ℝ (F X)) :=
  ⟨((tests X).eval x).mkContinuous 1 (fun f => by rw [one_mul]; exact value_bound f x),
    fun f hf => by rw [(Submodule.mem_bot ℝ).mp hf]; exact map_zero _,
    fun _ _ h => h.2 x⟩

theorem atom_bound (x : X) : ‖(atom x).val‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact value_bound f x

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

theorem clustered {I : Type*} [Fintype I] (v : I → F X) (x : ℕ → X) :
    ∃ (c : ℕ → lawspace (⊥ : Submodule ℝ (F X))) (L : lawspace (⊥ : Submodule ℝ (F X)))
      (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (c ∘ φ) atTop (𝓝 L) ∧
      ∀ i, (atom (x i)).val - (c i).val ∈ lawspace (Kernels.momentSpace v) := by
  let T : Option I → F X := fun i => i.elim (one X) v
  let A : lawspace (⊥ : Submodule ℝ (F X)) →ₗ[ℝ] (Option I → ℝ) :=
    { toFun := fun v j => v.val (T j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let u (i : ℕ) := A.rangeRestrict (atom (x i))
  let c := S ∘ u
  have hc (i) : (atom (x i)).val - (c i).val ∈ lawspace (Kernels.momentSpace v) := by
    have es : A (S (u i)) = A (atom (x i)) := congrArg
      (fun g => (g (u i) : LinearMap.range A).val) hS
    refine ⟨?_,((atom (x i) - c i) : lawspace (⊥ : Submodule ℝ (F X))).property.2⟩
    intro f hf
    induction hf using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl|⟨j,rfl⟩
      · exact sub_eq_zero.mpr (congrFun es none).symm
      · exact sub_eq_zero.mpr (congrFun es (some j)).symm
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | smul a x _ hx => rw [map_smul,hx,smul_zero]
  let C := ∑ j, ‖T j‖
  have ub (i) : u i ∈ Metric.closedBall 0 C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖A (atom (x i))‖ ≤ C
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ C from Finset.sum_nonneg
      fun _ _ => norm_nonneg _)).mpr
    intro j
    exact (value_bound (T j) (x i)).trans (Finset.single_le_sum (f := fun k => ‖T k‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ j))
  haveI : FiniteDimensional ℝ (LinearMap.range A) := by infer_instance
  letI := FiniteDimensional.proper ℝ (LinearMap.range A)
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall _ _).tendsto_subseq ub
  refine ⟨c,S v,φ,hφ,(S.continuous_of_finiteDimensional.tendsto v).comp hv,hc⟩

end ProjectiveMomentLifting.Moving
