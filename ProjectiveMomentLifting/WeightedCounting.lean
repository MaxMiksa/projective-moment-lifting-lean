import ProjectiveMomentLifting.WeightedSymmetry

noncomputable section
namespace ProjectiveMomentLifting.Weighted
open MeasureTheory Real Set
set_option maxHeartbeats 1200000


abbrev Space := EuclideanSpace ℝ (Fin 3)
def Y (z : Space) := Real.pi / 2 * (|z 0| * |z 1| + |z 0| * |z 2| + |z 1| * |z 2|)
variable {a : Space}

local instance : IsProbabilityMeasure (Dirichlet.law tilted) := Dirichlet.probability tiltedPos

def squares (z : Space) : Triple := fun i => (z i)^2

theorem squaresLaw (ha : ‖a‖ = 1) :
    MeasurePreserving squares (Haar.sphere ℝ a) (Dirichlet.law flat) := by
  have e := Dirichlet.sphere_squares (EuclideanSpace.basisFun (Fin 3) ℝ) ha
  have h : (fun z : Space => fun i =>
      Haar.height ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) z) = squares := by
    funext z i
    simp [Haar.height,EuclideanSpace.inner_single_left,squares,Real.norm_eq_abs]
  rw [h,Dirichlet.real_shape] at e
  norm_num at e
  exact e

theorem sphereIntegral (ha : ‖a‖ = 1) {f : Triple → ℝ} (hm : Measurable f) :
    (∫ z, f (squares z) ∂Haar.sphere ℝ a) = ∫ p, f p ∂Dirichlet.law flat := by
  rw [← integral_map (squaresLaw ha).measurable.aemeasurable hm.aestronglyMeasurable,
    (squaresLaw ha).map_eq]

theorem Y_eq (z : Space) : Y z = π / 2 * S (squares z) := by
  simp only [Y,S,squares,sqrt_sq_eq_abs]

theorem firstMarginal (w : Triple) (hw : ∀ i, 0 < w i) (i : Fin 3)
    {h : ℝ → ℝ} (hm : Measurable h) :
    (∫ p, h (p i) ∂Dirichlet.law w) =
      ∫ t, h t ∂Beta.law (w i) (Dirichlet.total w - w i) := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable,
    Dirichlet.marginal hw i]

theorem tiltedCount {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ t, |h t| ≤ C) :
    (∫ p, ∑ i, h (p i) ∂Dirichlet.law tilted) =
    ∫ q, ∑ i, h (q i) ∂LowLists.tail.μ := by
  have hi (i : Fin 3) : Integrable (fun p : Triple => h (p i)) (Dirichlet.law tilted) := by
    apply (integrable_const C).mono' (hm.comp (measurable_pi_apply i)).aestronglyMeasurable
    filter_upwards with p
    exact (Real.norm_eq_abs _).trans_le (hb _)
  rw [integral_finset_sum _ (fun i _ => hi i), LowLists.tail_mean hm hb]
  simp_rw [firstMarginal tilted tiltedPos _ hm]
  have he : (![1/2,1,1] : Fin 3 → ℝ) 2 = 1 := rfl
  simp only [tilted,shapes,Dirichlet.total,Fin.sum_univ_three,he]
  norm_num
  ring

theorem counting (ha : ‖a‖ = 1) {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ t, |h t| ≤ C) :
    (∫ z, Y z * (∑ i : Fin 3, h ((z i)^2)) ∂Haar.sphere ℝ a) =
    ∫ q, ∑ i, h (q i) ∂LowLists.tail.μ := by
  let f (p : Triple) := ∑ i, h (p i)
  have mf : Measurable f :=
    Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)
  have bf : ∃ B, ∀ p, ‖f p‖ ≤ B := by
    refine ⟨∑ _i : Fin 3, C, fun p => ?_⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (Real.norm_eq_abs _).trans_le (hb _))
  have hi : Integrable (fun p => edge p * f p) (Dirichlet.law flat) := by
    have hi := cubeInt flatPos (f := edge) (by unfold edge; fun_prop)
    simpa only [mul_comm] using hi.bdd_mul mf.aestronglyMeasurable bf
  have hj : Integrable f (Dirichlet.law tilted) := by
    obtain ⟨B,hB⟩ := bf
    exact (integrable_const B).mono' mf.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have hs (i : Fin 3) (p : Triple) : f (flip i p) = f p :=
    Equiv.sum_comp (Equiv.swap 0 i) (fun j => h (p j))
  simp_rw [Y_eq]
  change (∫ z, π / 2 * S (squares z) * f (squares z) ∂Haar.sphere ℝ a) = _
  exact (sphereIntegral ha (f := fun p => π / 2 * S p * f p)
    ((measurable_const.mul (show Measurable S by unfold S; fun_prop)).mul mf)).trans
    ((symmetricTilt mf hi hj hs).trans (tiltedCount hm hb))

end ProjectiveMomentLifting.Weighted
