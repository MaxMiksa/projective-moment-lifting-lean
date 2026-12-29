import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace ProjectiveMomentLifting.Discretization
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def barycenter (s : Set E) (n : ℕ) (p : stdSimplex ℝ (Fin n) × (Fin n → s)) : E :=
  ∑ i, p.1.val i • (p.2 i).val

theorem hull (s : Set E) :
    convexHull ℝ s = ⋃ n ≤ Module.finrank ℝ E + 1, range (barycenter s n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ι,hι,z,w,hz,ha,hw,hm,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let e := (Fintype.equivFin ι).symm
    have hn := ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have hs : (fun i => w (e i)) ∈ stdSimplex ℝ (Fin (Fintype.card ι)) :=
      ⟨fun i => (hw _).le, (e.sum_comp w).trans hm⟩
    refine mem_iUnion₂.mpr ⟨_, hn, (⟨_,hs⟩, fun i => ⟨z (e i), hz (mem_range_self _)⟩), ?_⟩
    exact (e.sum_comp (fun j => w j • z j)).trans he
  · intro hx
    obtain ⟨n,_,⟨w,z⟩,rfl⟩ := mem_iUnion₂.mp hx
    exact mem_convexHull_of_exists_fintype w.val (fun i => (z i).val)
      w.property.1 w.property.2 (fun i => (z i).property) rfl

theorem compact_hull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  rw [hull]
  apply (finite_le_nat _).isCompact_biUnion
  intro n _
  apply isCompact_range
  unfold barycenter
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem atomic {f : X → E} (hf : Continuous f) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (z : Fin n → X), n ≤ Module.finrank ℝ E + 1 ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • f (z i)) = ∫ x, f x ∂μ := by
  have hm : (∫ x, f x ∂μ) ∈ convexHull ℝ (range f) :=
    (convex_convexHull ℝ _).integral_mem (compact_hull (isCompact_range hf)).isClosed
      (Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (mem_range_self x))
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
  rw [hull] at hm
  obtain ⟨n,hn,⟨w,z⟩,hz⟩ := mem_iUnion₂.mp hm
  choose y hy using fun i => (z i).property
  refine ⟨n,w.val,y,hn,w.property.1,w.property.2,?_⟩
  simp_rw [hy]
  exact hz

/-- Take the moment coordinates and the test value together. -/
theorem joint {P : X → E} {h : X → ℝ} (hp : Continuous P) (hh : Continuous h) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (z : Fin n → X), (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) = 1 ∧ (∑ i, w i • P (z i)) = (∫ x, P x ∂μ) ∧
      (∑ i, w i * h (z i)) = ∫ x, h x ∂μ := by
  obtain ⟨n,w,z,_,hw,hm,he⟩ := atomic μ (hp.prodMk hh)
  have hi := (hp.prodMk hh).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨n,w,z,hw,hm,?_,?_⟩
  · have h₁ := congrArg (ContinuousLinearMap.fst ℝ E ℝ) he
    rw [map_sum, ← ContinuousLinearMap.integral_comp_comm _ hi] at h₁
    exact h₁
  · have h₂ := congrArg (ContinuousLinearMap.snd ℝ E ℝ) he
    rw [map_sum, ← ContinuousLinearMap.integral_comp_comm _ hi] at h₂
    exact h₂

end ProjectiveMomentLifting.Discretization
