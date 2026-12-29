import ProjectiveMomentLifting.WeightedStick

noncomputable section
namespace ProjectiveMomentLifting.Weighted
open MeasureTheory Real Set
set_option maxHeartbeats 1200000


local instance : IsProbabilityMeasure (Dirichlet.law flat) := Dirichlet.probability flatPos
local instance : IsProbabilityMeasure (Dirichlet.law tilted) := Dirichlet.probability tiltedPos

theorem cubeInt {w : Triple} (hw : ∀ i, 0 < w i) {f : Triple → ℝ}
    (hf : Continuous f) : Integrable f (Dirichlet.law w) := by
  haveI := Dirichlet.probability hw
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:Triple)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [Dirichlet.support hw] with p hp
  apply hC
  refine ⟨fun i => (hp.1 i).le,fun i => ?_⟩
  change p i ≤ 1
  rw [← hp.2]
  exact Finset.single_le_sum (f := p) (fun j _ => (hp.1 j).le) (Finset.mem_univ i)

def flip (i : Fin 3) (p : Triple) := p ∘ Equiv.swap 0 i
def orbit (f : Triple → ℝ) (p : Triple) := f p + f (flip 1 p) + f (flip 2 p)

theorem flipLaw (i : Fin 3) :
    MeasurePreserving (flip i) (Dirichlet.law flat) (Dirichlet.law flat) :=
  Dirichlet.relabel_law flatPos (Equiv.swap 0 i)

theorem orbitIntegral {f : Triple → ℝ} (hm : Measurable f)
    (hi : Integrable f (Dirichlet.law flat)) :
    (∫ p, orbit f p ∂Dirichlet.law flat) = 3 * ∫ p, f p ∂Dirichlet.law flat := by
  have hi' (i : Fin 3) : Integrable (fun p => f (flip i p)) (Dirichlet.law flat) :=
    ((flipLaw i).integrable_comp hm.aestronglyMeasurable).mpr hi
  have e (i : Fin 3) : (∫ p, f (flip i p) ∂Dirichlet.law flat) =
      ∫ p, f p ∂Dirichlet.law flat := by
    rw [← integral_map (flipLaw i).measurable.aemeasurable hm.aestronglyMeasurable,
      (flipLaw i).map_eq]
  have hsum : Integrable (fun p => f p + f (flip 1 p)) (Dirichlet.law flat) := hi.add (hi' 1)
  unfold orbit
  rw [integral_add hsum (hi' 2),integral_add hi (hi' 1),e,e]
  ring

def S (p : Triple) := √(p 0) * √(p 1) + √(p 0) * √(p 2) + √(p 1) * √(p 2)

theorem orbitEdge (p : Triple) :
    orbit edge p = S p := by
  simp [orbit,edge,S,flip,show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide,
    show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]
  ring

theorem symmetricTilt {f : Triple → ℝ} (hm : Measurable f)
    (hi : Integrable (fun p => edge p * f p) (Dirichlet.law flat))
    (hj : Integrable f (Dirichlet.law tilted))
    (hs : ∀ i p, f (flip i p) = f p) :
    (∫ p, π / 2 * S p * f p ∂Dirichlet.law flat) =
      ∫ p, f p ∂Dirichlet.law tilted := by
  have e (p : Triple) : π / 2 * S p * f p =
      π / 2 * orbit (fun q => edge q * f q) p := by
    rw [← orbitEdge]
    simp only [orbit,hs]
    ring
  simp_rw [e]
  rw [integral_const_mul,orbitIntegral (edgeMeas.mul hm) hi,tilt hm hi hj]
  have h := pi_pos
  field_simp
  ring

end ProjectiveMomentLifting.Weighted
