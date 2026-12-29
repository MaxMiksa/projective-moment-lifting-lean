import ProjectiveMomentLifting.OrbitLaw
import ProjectiveMomentLifting.RealIntegral

noncomputable section
namespace ProjectiveMomentLifting.Discount
open MeasureTheory Real

def u : ℝ := 3 + √(π^2/20 + π/5 - 1)

theorem u_pos : 0 < u := by unfold u; positivity

theorem u_lt : u < 3.35 := by
  have hp : π < 22/7 := by linarith [RealIntegral.piBracket.2]
  have h : π^2/20 + π/5 - 1 < (0.35:ℝ)^2 := by
    nlinarith [pi_pos]
  unfold u
  linarith [(Real.sqrt_lt' (by norm_num : (0:ℝ) < 0.35)).mpr h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem absolute_mean {g : Ω → ℝ} (hi : Integrable g μ)
    (hs : Integrable (fun z => g z ^ 2) μ) :
    (∫ z, |g z| ∂μ) ≤ √(∫ z, g z ^ 2 ∂μ) := by
  let m := ∫ z, |g z| ∂μ
  have h := integral_mono
    (show Integrable (fun z => 2*m*|g z|) μ from hi.abs.const_mul _)
    (show Integrable (fun z => g z ^ 2 + m ^ 2) μ from hs.add (integrable_const _))
    (fun z => by nlinarith [sq_nonneg (|g z| - m), sq_abs (g z)])
  rw [integral_const_mul, integral_add hs (integrable_const _), integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  apply Real.le_sqrt_of_sq_le
  change 2*m*m ≤ _ at h
  change m^2 ≤ _
  linarith

theorem fluctuation {Y F : Ω → ℝ} {b r : ℝ}
    (hi : Integrable Y μ) (hm : (∫ z, Y z ∂μ) = 1)
    (hs : Integrable (fun z => (Y z - 1)^2) μ)
    (hf : Integrable F μ) (h : ∀ᵐ z ∂μ, |F z - b| ≤ r) :
    |(∫ z, Y z * F z ∂μ) - ∫ z, F z ∂μ| ≤
      √(∫ z, (Y z - 1)^2 ∂μ) * r := by
  have hr : 0 ≤ r := by
    obtain ⟨z,hz⟩ := h.exists
    exact (abs_nonneg _).trans hz
  let g := fun z => Y z - 1
  have hg : Integrable g μ := hi.sub (integrable_const _)
  have hzero : (∫ z, g z ∂μ) = 0 := by
    unfold g
    rw [integral_sub hi (integrable_const _), hm, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  let D := fun z => g z * (F z - b)
  have hd : ∀ᵐ z ∂μ, ‖D z‖ ≤ |g z| * r := by
    filter_upwards [h] with z hz
    rw [Real.norm_eq_abs, show D z = g z * (F z - b) from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have iD : Integrable D μ := (hg.abs.mul_const r).mono'
    (hg.aestronglyMeasurable.mul (hf.aestronglyMeasurable.sub aestronglyMeasurable_const)) hd
  have he : (fun z => Y z * F z) = fun z => D z + g z * b + F z := by
    funext z
    unfold D g
    ring
  rw [he, integral_add (f := fun z => D z + g z * b) (iD.add (hg.mul_const b)) hf, integral_add iD (hg.mul_const b),
    integral_mul_const, hzero, zero_mul, add_zero, add_sub_cancel_right, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae iD.norm
    (hg.abs.mul_const r) hd).trans ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (absolute_mean hg hs) hr

end ProjectiveMomentLifting.Discount
