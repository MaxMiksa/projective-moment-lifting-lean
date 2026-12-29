import ProjectiveMomentLifting.Identification
import ProjectiveMomentLifting.Finite

/-! Projector-valued empirical distributions and arbitrary probability
mixtures of completions of the flat direction. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoLaw
open MeasureTheory Quotient
open scoped BoundedContinuousFunction ComplexConjugate
variable {K : Type*} [RCLike K] {d : ℕ}
abbrev Frames (K : Type*) [RCLike K] (d : ℕ) := {U : Square K d // Quotient.Basis U}
local notation "Y" => Frames K d
local notation "X" => Square K d

def P (x : Vec K d) : X := fun i j => x i * conj (x j)
def col (i : Fin d) (y : Y) := P (y.val i)

theorem continuous_P : Continuous (P (K := K) (d := d)) := by
  unfold P
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).mul (continuous_apply j).star

theorem continuous_col (i : Fin d) : Continuous (col (K := K) i) :=
  continuous_P.comp ((continuous_apply i).comp
    (continuous_subtype_val (p := Quotient.Basis (K := K) (d := d))))

theorem compact : CompactSpace Y := by
  have hc : IsClosed {U : Square K d | Basis U} := by
    simp only [Quotient.Basis,Quotient.Gram,Set.setOf_and,Set.setOf_forall]
    apply IsClosed.inter <;>
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (continuous_finset_sum _ fun k _ => by simp only [starRingEnd_apply]; fun_prop) continuous_const
  have ht : IsCompact (Metric.closedBall (0 : Square K d) 1) := isCompact_closedBall _ _
  change CompactSpace {U : Square K d // Quotient.Basis U}
  apply isCompact_iff_compactSpace.mp
  apply ht.of_isClosed_subset hc
  intro U hu
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have ht : ‖U i j‖^2 ≤ ∑ k, ‖U i k‖^2 :=
    Finset.single_le_sum (f := fun k => ‖U i k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he : (∑ k, ‖U i k‖^2) = 1 := row_unit hu i
  nlinarith


end ProjectiveMomentLifting.OrthoLaw
