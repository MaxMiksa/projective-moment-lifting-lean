import ProjectiveMomentLifting.Grouped
import ProjectiveMomentLifting.Parseval

noncomputable section
namespace ProjectiveMomentLifting.LinearBounds
open Grouped Parseval
variable {F G Y X B M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Q : Submodule ℝ F} {u : G} {e : F} {S : F →ₗ[ℝ] G}
  {P : Submodule ℝ Y} {H : Submodule ℝ (X → ℝ)} {s : Slice P B M}
  {d : ℝ} (a : Slice.Tests s H d)

/-- Identify each element of the basis-sum range with the image of
a ray test. No regularity of the inverse of the sum map is required. -/
structure Realization (s : Slice P B M) (d : ℝ) (S : F →ₗ[ℝ] G)
    (mean weighted : F → F) where
  μ : M → F →L[ℝ] ℝ
  h : G →L[ℝ] ℝ
  iso : ∀ i, Isotropic d S mean weighted (μ i) h
  realize : ∀ x : P, ∃ f, ‖S f‖ = ‖x‖ ∧ ∀ i, s.T i x = d * μ i f

variable [Nonempty M] [Nontrivial P]

theorem gamma_linear (p : Plan) (a : Slice.Tests s H p.d)
    (m : Marginals p Q u e S) (r : Realization s p.d S m.mean m.weighted) :
    a.gamma ≤ if p.n = 2 then 3*(p.d:ℝ) + 13 else 4*(p.d:ℝ) + 9 := by
  rw [a.gamma_peak]
  apply (peak_spec s.T s.bounded).2
  intro i x
  obtain ⟨f,hx,hi⟩ := r.realize x
  rw [hi, ← hx]
  exact m.parseval_linear (r.iso i) f

theorem sharp_dimension_bounds (p : Plan) (a : Slice.Tests s H p.d)
    (m : Marginals p Q u e S) (r : Realization s p.d S m.mean m.weighted) :
    a.gamma ≤ (p.d:ℝ)*(2*p.L) + 1 := by
  rw [a.gamma_peak]
  apply (peak_spec s.T s.bounded).2
  intro i x
  obtain ⟨f,hx,hi⟩ := r.realize x
  rw [hi, ← hx]
  exact m.split.frame_bound (by linarith [p.dimension]) (by linarith [p.bounds.1])
    (r.iso i).probability (r.iso i).haar (m.trace_identity (r.iso i)) f

theorem package (p : Plan) (a : Slice.Tests s H p.d)
    (m : Marginals p Q u e S) (r : Realization s p.d S m.mean m.weighted) (b : B) :
    a.gamma = a.gammaSigned ∧ a.gamma = (p.d:ℝ)*s.cIso p.d b - 1 ∧
    (p.n = 2 → a.gamma ≤ min (5*(p.d:ℝ)+1) (3*(p.d:ℝ)+13)) ∧
    (p.n = 1 → a.gamma ≤ min (6*(p.d:ℝ)+1) (4*(p.d:ℝ)+9)) := by
  have hl := gamma_linear p a m r
  have hs := sharp_dimension_bounds p a m r
  refine ⟨a.nonnegative_eq_signed, a.exact_offset b, fun h => le_min ?_ ?_,
    fun h => le_min ?_ ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (p.bounds.2.2.1 h).1 (Nat.cast_nonneg (α := ℝ) p.d)]
  · simpa only [if_pos h] using hl
  · nlinarith [mul_le_mul_of_nonneg_left (p.bounds.2.2.2 h).1 (Nat.cast_nonneg (α := ℝ) p.d)]
  · simpa [h] using hl

theorem patch_thirteen (a : Slice.Tests s H 3)
    (m : Patch Q u e S) (r : Realization s 3 S m.mean m.weighted) : a.gamma ≤ 13 := by
  rw [a.gamma_peak]
  apply (peak_spec s.T s.bounded).2
  intro i x
  obtain ⟨f,hx,hi⟩ := r.realize x
  rw [hi, ← hx]
  exact m.parseval_thirteen (r.iso i) f

end ProjectiveMomentLifting.LinearBounds
