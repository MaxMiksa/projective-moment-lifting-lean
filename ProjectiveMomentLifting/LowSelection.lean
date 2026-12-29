import ProjectiveMomentLifting.LowSelectionCore
import ProjectiveMomentLifting.LowLists

/-!
# Simultaneous selection on real projective two-space

All three probability kernels use the same Borel section. The common
remainder is kept together: it is recovered from the tail law after
removing its zeroth and first latitude moments.
-/
noncomputable section
namespace ProjectiveMomentLifting.LowSelection
open MeasureTheory Borel Kernels Grouped OrbitLaw Haar ProjectiveModel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (c : Chart ℝ E)
local notation "X" => Rays c
local notation "Y" => ProjectiveModel.Frames ℝ E 3

def constantPart (f : F X) : F X :=
  (∫ y, value f y ∂isotropic c) • one X

def quadraticPart (f : F X) : F X :=
  weighted (isotropic c) (coordinates b c) f

def remainder (f : F X) : F X :=
  operator (kernel b c LowLists.tail) (frameSum c f) +
    (6:ℝ) • quadraticPart b c f - (2:ℝ) • constantPart c f

theorem pair_difference (f : F X) :
    (2:ℝ) • operator (kernel b c LowLists.pair) (frameSum c f) -
      operator (kernel b c LowLists.tail) (frameSum c f) =
    (2:ℝ) • equatorial b c f + (15/2:ℝ) • quadraticPart b c f -
      (3/2:ℝ) • constantPart c f := by
  apply Borel.ext
  intro x
  obtain ⟨hm,hb,-⟩ := statistics c f x
  obtain ⟨h₀,h₁⟩ := real_moments b c f x
  change 2 * value (operator (kernel b c LowLists.pair) (frameSum c f)) x -
      value (operator (kernel b c LowLists.tail) (frameSum c f)) x =
    2 * value (equatorial b c f) x +
      15/2 * value (weighted (isotropic c) (coordinates b c) f) x -
      3/2 * ((∫ y, value f y ∂isotropic c) * 1)
  rw [evaluation,evaluation,equatorial_eval,mul_one,← h₀,← h₁]
  exact LowLists.difference hm hb

def probabilityLaw (q : ListLaws.Law 3) := law (kernel b c q)

def patch : Patch (momentSpace (coordinates b c)) (one Y) (one X) (frameSum c) where
  A := probabilityLaw b c axial
  tail := probabilityLaw b c LowLists.tail
  pair := probabilityLaw b c LowLists.pair
  equatorial := equatorial b c
  mean := constantPart c
  weighted := quadraticPart b c
  reflected := remainder b c
  lebesgue := fun _ => 0
  fixed := fixed_sum b c
  tailLaw f := by
    change operator (kernel b c LowLists.tail) (frameSum c f) = _
    unfold remainder
    module
  pairLaw f := by
    change (2:ℝ) • operator (kernel b c LowLists.pair) (frameSum c f) = _
    have he := congrArg (fun v : F X => v + operator (kernel b c LowLists.tail) (frameSum c f))
      (pair_difference b c f)
    unfold remainder
    convert he using 1 <;> module
  constants f := (momentSpace (coordinates b c)).smul_mem _
    (Submodule.subset_span (Set.mem_insert _ _))
  second := weighted_mem (isotropic c) (coordinates b c)

theorem right_inverse :
    Selection.selection (momentSpace (coordinates b c)) (frameSum c) 4 :=
  Selection.exceptional (patch b c) (law_kernel (kernel b c axial))
    (law_kernel (kernel b c LowLists.tail)) (law_kernel (kernel b c LowLists.pair))

theorem simultaneous :
    ∃ s : Chart ℝ E, Selection.selection (momentSpace (feature (p := index) b s))
      (sumMap (ray (p := index) s) (ray_meas s)) 4 :=
  let s := Classical.choice (exists_chart (p := index) b)
  ⟨s,right_inverse b s⟩

end ProjectiveMomentLifting.LowSelection
