import ProjectiveMomentLifting.Kernels
import ProjectiveMomentLifting.LinearBounds

/-! The isotropic indices are actual probability measures. The range is
taken on continuous tests, with the ambient norm on bounded Borel tests. -/
noncomputable section
set_option synthInstance.maxHeartbeats 150000
namespace ProjectiveMomentLifting.Measured
open Borel Kernels MeasureTheory Grouped Parseval
open scoped ENNReal

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] {d : ℕ} {v : I → F X} {e : Fin d → Y → X}

def expectation (μ : Measure X) [IsProbabilityMeasure μ] : F X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, value f x ∂μ
      map_add' := fun f g => integral_add (integrable_value f _) (integrable_value g _)
      map_smul' := fun c f => integral_smul c (value f) }
    1 (fun f => by
      have h := norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall (value_bound f))
      simpa using h)

theorem expectation_bound (μ : Measure X) [IsProbabilityMeasure μ] :
    Selection.tv (F X) (expectation μ) ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  change ‖∫ x, value f x ∂μ‖ ≤ _
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall (value_bound f))

theorem expectation_one (μ : Measure X) [IsProbabilityMeasure μ] :
    expectation μ (one X) = 1 := by
  change (∫ _x, (1 : ℝ) ∂μ) = 1
  simp

structure Iso (d : ℕ) (v : I → F X) where
  law : Measure X
  prob : IsProbabilityMeasure law
  moment : ∀ y, (d:ℝ) * (∫ x, overlap v x y ∂law) = 1

attribute [instance] Iso.prob

theorem overlap_integrable (v : I → F X) (y : X) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x => overlap v x y) μ :=
  integrable_finset_sum _ fun i _ => (integrable_value (v i) μ).mul_const _

theorem Iso.weighted_mean (a : Iso d v) (μ : Measure X) [IsFiniteMeasure μ] (f : F X) :
    (d:ℝ) * expectation a.law (weighted μ v f) = ∫ y, value f y ∂μ := by
  have he (y : X) : (d:ℝ) * (∑ i, expectation a.law (v i) * value (v i) y) = 1 := by
    have h := a.moment y
    unfold overlap at h
    rw [integral_finset_sum _ (fun i _ => (integrable_value (v i) a.law).mul_const _)] at h
    simp_rw [integral_mul_const] at h
    exact h
  have hi (i : I) : Integrable (fun y => value (v i) y * value f y) μ :=
    (integrable_const (‖v i‖*‖f‖)).mono'
      ((measurable_value _).mul (measurable_value _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul (value_bound _ _) (value_bound _ _) (norm_nonneg _) (norm_nonneg _))
  rw [weighted, map_sum]
  simp_rw [map_smul, smul_eq_mul, ← integral_mul_const]
  rw [← integral_finset_sum _ (fun i _ => (hi i).mul_const _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  calc
    _ = ((d:ℝ) * ∑ i, expectation a.law (v i) * value (v i) y) * value f y := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by rw [he,one_mul]

def empirical (x : Fin d → X) : Measure X :=
  (d : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

theorem empirical_probability (hd : 0 < d) (x : Fin d → X) :
    IsProbabilityMeasure (empirical x) := by
  constructor
  rw [empirical, Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  simpa using ENNReal.inv_mul_cancel
    (show (d:ℝ≥0∞) ≠ 0 by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d)

variable [MeasurableSingletonClass X]

theorem empirical_eval (hd : 0 < d) (x : Fin d → X) {f : X → ℝ} (_hf : Measurable f) :
    (d:ℝ) * (∫ z, f z ∂empirical x) = ∑ i, f (x i) := by
  rw [empirical, integral_smul_measure, integral_finset_sum_measure (fun _ _ => integrable_dirac)]
  simp_rw [integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  exact mul_inv_cancel_left₀ (by exact_mod_cast hd.ne') _

omit [MeasurableSingletonClass X] in
theorem measurable_overlap (v : I → F X) (y : X) : Measurable fun x => overlap v x y :=
  Finset.measurable_sum _ fun i _ => (measurable_value (v i)).mul_const _

def ofBasis (hd : 0 < d) (he : ∀ b y, ∑ i, overlap v (e i b) y = 1) (b : Y) : Iso d v where
  law := empirical fun i => e i b
  prob := empirical_probability hd _
  moment y := (empirical_eval hd _ (measurable_overlap v y)).trans (he b y)

def Iso.push (a : Iso d v) (u : X ≃ X) (hu : Measurable u)
    (ho : ∀ x y, overlap v (u x) (u y) = overlap v x y) : Iso d v where
  law := a.law.map u
  prob := isProbabilityMeasure_map hu.aemeasurable
  moment y := by
    obtain ⟨z,rfl⟩ := u.surjective y
    rw [integral_map hu.aemeasurable (measurable_overlap v _).aestronglyMeasurable]
    simp_rw [ho]
    exact a.moment z

omit [MeasurableSpace Y] in
theorem push_basis (hd : 0 < d) (he : ∀ b y, ∑ i, overlap v (e i b) y = 1)
    (u : X ≃ X) (hu : Measurable u) (ho : ∀ x y, overlap v (u x) (u y) = overlap v x y)
    {a b : Y} (h : ∀ i, u (e i a) = e i b) :
    (ofBasis hd he a).push u hu ho = ofBasis hd he b := by
  classical
  suffices ((empirical fun i => e i a).map u) = empirical fun i => e i b by
    unfold Iso.push ofBasis
    congr
  ext s hs
  rw [Measure.map_apply hu hs]
  simp only [empirical, Measure.smul_apply, Measure.finset_sum_apply,
    Measure.dirac_apply' _ (hu hs), Measure.dirac_apply' _ hs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Set.indicator]
  change (if u (e i a) ∈ s then _ else _) = _
  rw [h]
  rfl

end ProjectiveMomentLifting.Measured
