import ProjectiveMomentLifting.CyclicOperator
import ProjectiveMomentLifting.DiscountEstimate

noncomputable section
open MeasureTheory
namespace ProjectiveMomentLifting.Cyclic

def variation (s : Samples) := (∑ i, |operator s i|) / 12

theorem variation_nonneg (s : Samples) : 0 ≤ variation s :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrated_bound (W : Ω → Samples)
    (hi : Integrable (fun z => variation (W z)) μ)
    (hf : Integrable (fun z => form (W z) (W z)) μ) :
    (∫ z, variation (W z) ∂μ)^2 ≤ ∫ z, form (W z) (W z) ∂μ := by
  let m := ∫ z, variation (W z) ∂μ
  have h := integral_mono
    (show Integrable (fun z => 2*m*variation (W z)) μ from hi.const_mul _)
    (show Integrable (fun z => form (W z) (W z) + m^2) μ from hf.add (integrable_const _))
    (fun z => by
      have hz : variation (W z)^2 ≤ form (W z) (W z) := orbit_bound _
      nlinarith [sq_nonneg (variation (W z) - m)])
  rw [integral_const_mul, integral_add hf (integrable_const _), integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  change 2*m*m ≤ _ at h
  change m^2 ≤ _
  linarith

def action (W F : Samples) := (∑ i, operator W i * F i)/12

theorem action_le (W F : Samples) {r : ℝ} (hr : ∀ i, |F i| ≤ r) :
    |action W F| ≤ variation W * r := by
  rw [action, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 12), variation,
    div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)

theorem action_integral_le (W F : Ω → Samples) {r : ℝ}
    (hr : ∀ᵐ z ∂μ, ∀ i, |F z i| ≤ r)
    (hi : Integrable (fun z => variation (W z)) μ)
    (hf : Integrable (fun z => form (W z) (W z)) μ)
    (hm : AEStronglyMeasurable (fun z => action (W z) (F z)) μ) :
    |∫ z, action (W z) (F z) ∂μ| ≤ Real.sqrt (∫ z, form (W z) (W z) ∂μ) * r := by
  obtain ⟨z,hz⟩ := hr.exists
  have hr' := (abs_nonneg _).trans (hz 0)
  have hd : ∀ᵐ z ∂μ, ‖action (W z) (F z)‖ ≤ variation (W z) * r := by
    filter_upwards [hr] with y hy
    rw [Real.norm_eq_abs]
    exact action_le _ _ hy
  have h := (hi.mul_const r).mono' hm hd
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae h.norm
    (hi.mul_const r) hd).trans ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (integrated_bound W hi hf)) hr'

end ProjectiveMomentLifting.Cyclic
