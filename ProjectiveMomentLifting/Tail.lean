import ProjectiveMomentLifting.Latitude
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute integrability and exchange of the triangular latitude integral. -/
noncomputable section
namespace ProjectiveMomentLifting.Tail
open MeasureTheory Set Real
open ProjectiveMomentLifting.Latitude

abbrev unitMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private theorem unit_ae : ∀ᵐ t ∂unitMeasure, t ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

private theorem below {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ t, (if t < s then f t else 0) ∂unitMeasure) = ∫ t in (0 : ℝ)..s, f t := by
  change (∫ t, (Iio s).indicator f t ∂unitMeasure) = _
  rw [integral_indicator measurableSet_Iio, unitMeasure,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioo, min_eq_left hs.2.le,
    intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]

private theorem above {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ s, (if t < s then f s else 0) ∂unitMeasure) = ∫ s in t..1, f s := by
  change (∫ s, (Ioi t).indicator f s ∂unitMeasure) = _
  rw [integral_indicator measurableSet_Ioi, unitMeasure,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioo, max_eq_left ht.1.le,
    intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo]

/-- The apparent pole is compensated by the length of the vertical section. -/
theorem triangle_integrable {w : ℝ → ℝ} (hw : Measurable w)
    (hi : IntegrableOn w (Ioo (0 : ℝ) 1)) :
    Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then w p.1 / p.1 else 0)
      (unitMeasure.prod unitMeasure) := by
  have hm : Measurable (fun p : ℝ × ℝ => if p.2 < p.1 then w p.1 / p.1 else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hw.comp measurable_fst).div measurable_fst) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with s
    exact (integrable_const (w s / s)).indicator measurableSet_Iio
  · refine (show Integrable w unitMeasure from hi).norm.congr ?_
    filter_upwards [unit_ae] with s hs
    change ‖w s‖ = ∫ t, ‖if t < s then w s / s else 0‖ ∂unitMeasure
    simp only [apply_ite norm, norm_zero]
    rw [below hs (fun _ => ‖w s / s‖), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, norm_div, Real.norm_eq_abs s, abs_of_pos hs.1, mul_div_cancel₀ _ hs.1.ne']

theorem weight_integrable : IntegrableOn weight (Ioo (0 : ℝ) 1) := by
  have h : IntervalIntegrable weight volume 0 1 := by
    unfold weight
    exact ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
  exact integrableOn_Ioc_iff_integrableOn_Ioo.mp h.1

def kernel (h : ℝ → ℝ) (s t : ℝ) :=
  h t * (if t < s then 2 * weight s / s else 0)

theorem kernel_integrable {h : ℝ → ℝ} (hm : Measurable h)
    {C : ℝ} (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |h t| ≤ C) :
    Integrable (Function.uncurry (kernel h)) (unitMeasure.prod unitMeasure) := by
  have hw : Measurable (fun s => 2 * weight s) := by
    unfold weight
    exact measurable_const.mul ((measurable_const.mul (measurable_id.pow_const _)).add
      (measurable_const.mul (measurable_id.pow_const _)))
  refine (triangle_integrable hw (weight_integrable.const_mul _)).bdd_mul'
    (hm.comp measurable_snd).aestronglyMeasurable (c := C) ?_
  have ht : ∀ᵐ p ∂unitMeasure.prod unitMeasure, p.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae unit_ae
  filter_upwards [ht] with p hp
  exact (Real.norm_eq_abs _).trans_le (hb p.2 hp)

theorem vertical (h : ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ t, kernel h s t ∂unitMeasure) =
      weight s * (2 / s * ∫ t in (0 : ℝ)..s, h t) := by
  unfold kernel
  simp only [mul_ite, mul_zero]
  rw [below hs (fun t => h t * (2 * weight s / s)), intervalIntegral.integral_mul_const]
  ring

theorem horizontal (h : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ s, kernel h s t ∂unitMeasure) = (2 - 3 * √t + 1 / √t) * h t := by
  unfold kernel
  rw [integral_const_mul, above ht (fun s => 2 * weight s / s),
    tail_integral ht.1 ht.2.le, mul_comm]

variable {h : ℝ → ℝ} {C : ℝ}

/-- Both sides are genuine integrable functions, including at the singular end. -/
theorem tail_integrable (hm : Measurable h)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |h t| ≤ C) :
    IntervalIntegrable (fun s => weight s * (2 / s * ∫ t in (0 : ℝ)..s, h t)) volume 0 1 ∧
    IntervalIntegrable (fun t => (2 - 3 * √t + 1 / √t) * h t) volume 0 1 := by
  have hi := kernel_integrable hm hb
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hi.integral_prod_left.congr (unit_ae.mono fun _ hs => vertical h hs)
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hi.integral_prod_right.congr (unit_ae.mono fun _ ht => horizontal h ht)

/-- Fubini for the two complementary coordinates of the exceptional three-dimensional law. -/
theorem tail_fubini (hm : Measurable h)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |h t| ≤ C) :
    (∫ s in (0 : ℝ)..1, weight s * (2 / s * ∫ t in (0 : ℝ)..s, h t)) =
    ∫ t in (0 : ℝ)..1, (2 - 3 * √t + 1 / √t) * h t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ s, ∫ t, kernel h s t ∂unitMeasure ∂unitMeasure :=
      integral_congr_ae (unit_ae.mono fun _ hs => (vertical h hs).symm)
    _ = ∫ t, ∫ s, kernel h s t ∂unitMeasure ∂unitMeasure :=
      integral_integral_swap (kernel_integrable hm hb)
    _ = _ := integral_congr_ae (unit_ae.mono fun _ ht => horizontal h ht)

/-- After the reflected latitude cancels, the signed density is the affine
kernel times the real three-dimensional Beta density. -/
theorem exceptional_integral (hm : Measurable h)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |h t| ≤ C) :
    (∫ t in (0 : ℝ)..1, (2 + weight t) * h t) -
      (∫ s in (0 : ℝ)..1, weight s * (2 / s * ∫ t in (0 : ℝ)..s, h t)) =
    ∫ t in (0 : ℝ)..1, ((15 * t - 3) / (4 * √t)) * h t := by
  have hi : IntervalIntegrable (fun t => (2 + weight t) * h t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hw : Integrable (fun t => 2 + weight t) unitMeasure :=
      (integrable_const (2 : ℝ)).add weight_integrable
    have hh : ∀ᵐ t ∂unitMeasure, ‖h t‖ ≤ C :=
      unit_ae.mono fun t ht => (Real.norm_eq_abs _).trans_le (hb t ht)
    simpa only [mul_comm] using hw.bdd_mul' hm.aestronglyMeasurable hh
  rw [tail_fubini hm hb, ← intervalIntegral.integral_sub hi (tail_integrable hm hb).2,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [unit_ae] with t ht
  rw [← sub_mul, ← exceptional_density ht.1 ht.2.le, tail_integral ht.1 ht.2.le]

end ProjectiveMomentLifting.Tail
