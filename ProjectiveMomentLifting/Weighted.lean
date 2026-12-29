import ProjectiveMomentLifting.WeightedMoments

noncomputable section
namespace ProjectiveMomentLifting.Weighted
open MeasureTheory Real Set
set_option maxHeartbeats 1200000


local instance : IsProbabilityMeasure (Dirichlet.law flat) := Dirichlet.probability flatPos
local instance : IsProbabilityMeasure (Dirichlet.law tilted) := Dirichlet.probability tiltedPos

theorem meanDensity :
    (∫ p, π / 2 * S p ∂Dirichlet.law flat) = 1 := by
  have h := symmetricTilt (f := fun _ => 1) measurable_const
    (cubeInt flatPos (by unfold edge; fun_prop)) (integrable_const _) (fun _ _ => rfl)
  simpa using h

variable {a : Space}

theorem mean (ha : ‖a‖ = 1) : (∫ z, Y z ∂Haar.sphere ℝ a) = 1 := by
  simp_rw [Y_eq]
  exact (sphereIntegral ha (f := fun p => π / 2 * S p) (by unfold S; fun_prop)).trans meanDensity

theorem second (ha : ‖a‖ = 1) :
    (∫ z, Y z ^ 2 ∂Haar.sphere ℝ a) = π^2/20 + π/5 := by
  simp_rw [Y_eq,mul_pow]
  rw [integral_const_mul,sphereIntegral ha (f := fun p => S p ^ 2) (by unfold S; fun_prop),
    secondMoment]
  have hp := Real.pi_pos
  field_simp
  ring

theorem variance (ha : ‖a‖ = 1) :
    (∫ z, (Y z - 1)^2 ∂Haar.sphere ℝ a) = π^2/20 + π/5 - 1 := by
  have hi {f : Triple → ℝ} (hf : Continuous f) :
      Integrable (fun z => f (squares z)) (Haar.sphere ℝ a) :=
    ((squaresLaw ha).integrable_comp hf.aestronglyMeasurable).mpr (cubeInt flatPos hf)
  have h₁ : Integrable (fun z => Y z ^ 2) (Haar.sphere ℝ a) := by
    simp_rw [Y_eq]
    exact hi (f := fun p => (π / 2 * S p)^2) (by unfold S; fun_prop)
  have h₂ : Integrable (fun z => 2 * Y z) (Haar.sphere ℝ a) := by
    simp_rw [Y_eq]
    exact hi (f := fun p => 2 * (π / 2 * S p)) (by unfold S; fun_prop)
  have h₃ : Integrable (fun z => Y z ^ 2 - 2 * Y z) (Haar.sphere ℝ a) := h₁.sub h₂
  simp_rw [show ∀ z, (Y z - 1)^2 = Y z ^ 2 - 2 * Y z + 1 by intro z; ring]
  rw [integral_add h₃ (integrable_const _),integral_sub h₁ h₂,integral_const_mul,
    mean ha,second ha,integral_const]
  simp
  ring

end ProjectiveMomentLifting.Weighted
