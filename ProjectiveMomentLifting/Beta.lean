import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Beta shape shifts and the affine reproducing kernel. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ProjectiveMomentLifting.Beta

def weight (a b t : ℝ) := t ^ (a - 1) * (1 - t) ^ (b - 1)
def Z (a b : ℝ) := ∫ t in Ioo (0 : ℝ) 1, weight a b t

variable {a b t : ℝ}

private theorem left_int (ha : 0 < a) (b : ℝ) :
    IntervalIntegrable (weight a b) volume 0 (1 / 2) := by
  unfold weight
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    exact (continuous_const.sub continuous_id).continuousAt.rpow_const
      (Or.inl (by change (1 : ℝ) - x ≠ 0; linarith [hx.2]))

theorem weight_int (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (weight a b) volume 0 1 := by
  refine (left_int ha b).trans ?_
  rw [IntervalIntegrable.iff_comp_neg]
  convert ((left_int hb a).comp_add_right 1).symm using 1
  · ext x
    simp only [weight, Function.comp_apply]
    rw [mul_comm]
    congr 2 <;> ring
  · norm_num
  · norm_num

theorem integrable_weight (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (weight a b) (Ioo 0 1) :=
  integrableOn_Ioc_iff_integrableOn_Ioo.mp (weight_int ha hb).1

theorem weight_pos (a b : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < weight a b t :=
  mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

theorem Z_pos (ha : 0 < a) (hb : 0 < b) : 0 < Z a b := by
  unfold Z
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => (weight_pos a b h).le)
    (integrable_weight ha hb)]
  rw [Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_self_of_subset_right (show Ioo (0 : ℝ) 1 ⊆ Function.support (weight a b)
      from fun _ h => (weight_pos a b h).ne')]
  exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr zero_lt_one)

theorem shift_left (a b : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    weight (a + 1) b t = t * weight a b t := by
  unfold weight
  rw [add_sub_cancel_right, ← mul_assoc, mul_comm t, ← Real.rpow_add_one ht.1.ne',
    sub_add_cancel]

theorem shift_right (a b : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    weight a (b + 1) t = (1 - t) * weight a b t := by
  unfold weight
  rw [add_sub_cancel_right, mul_left_comm, mul_comm (1 - t),
    ← Real.rpow_add_one (sub_pos.mpr ht.2).ne', sub_add_cancel]

theorem recurrence (ha : 0 < a) (hb : 0 < b) :
    a * Z a (b + 1) = b * Z (a + 1) b := by
  let F := fun x : ℝ => x ^ a * (1 - x) ^ b
  have hc : ContinuousOn F (Icc 0 1) := by
    unfold F
    exact ((continuous_id.rpow_const (fun _ => Or.inr ha.le)).mul
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hb.le))).continuousOn
  have der : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F
      (a * weight a (b + 1) x - b * weight (a + 1) b x) x := by
    intro x hx
    have u := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.1.ne')
    have v := ((hasDerivAt_id' x).const_sub (1 : ℝ)).rpow_const (p := b)
      (Or.inl (sub_pos.mpr hx.2).ne')
    convert u.mul v using 1
    simp only [weight, add_sub_cancel_right]
    ring
  have h := (weight_int ha (show 0 < b + 1 by linarith)).const_mul a
  have k := (weight_int (show 0 < a + 1 by linarith) hb).const_mul b
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc der (h.sub k)
  rw [intervalIntegral.integral_sub h k, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at e
  apply sub_eq_zero.mp
  simpa [F, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne', Z] using e

theorem partition (ha : 0 < a) (hb : 0 < b) :
    Z (a + 1) b + Z a (b + 1) = Z a b := by
  unfold Z
  rw [← integral_add (integrable_weight (show 0 < a + 1 by linarith) hb)
    (integrable_weight ha (show 0 < b + 1 by linarith))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [shift_left a b hx, shift_right a b hx]
  ring

def law (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    (fun t => ENNReal.ofReal (weight a b t / Z a b))

theorem integral_law (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ t, f t ∂law a b) = (∫ t in Ioo (0 : ℝ) 1, weight a b t * f t) / Z a b := by
  have hm : Measurable (fun t => ENNReal.ofReal (weight a b t / Z a b)) := by
    unfold weight
    exact (((measurable_id.pow_const _).mul
      ((measurable_const.sub measurable_id).pow_const _)).div_const _).ennreal_ofReal
  rw [law, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [ENNReal.toReal_ofReal (div_pos (weight_pos a b hx) (Z_pos ha hb)).le, smul_eq_mul]
  ring

theorem mass (ha : 0 < a) (hb : 0 < b) : (∫ _ : ℝ, (1 : ℝ) ∂law a b) = 1 := by
  rw [integral_law ha hb]
  simp only [mul_one]
  exact div_self (Z_pos ha hb).ne'

theorem probability (ha : 0 < a) (hb : 0 < b) : IsProbabilityMeasure (law a b) := by
  have h := mass ha hb
  rw [integral_const, smul_eq_mul, mul_one, Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

theorem support (a b : ℝ) : ∀ᵐ t ∂law a b, t ∈ Ioo (0 : ℝ) 1 :=
  Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioo)

theorem tilt_left (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ t, f t ∂law (a + 1) b) = (a + b) / a * ∫ t, t * f t ∂law a b := by
  have ha' : 0 < a + 1 := by linarith
  have hz : (a + b) * Z (a + 1) b = a * Z a b := by
    nlinarith [recurrence ha hb, congrArg (fun x => a * x) (partition ha hb)]
  rw [integral_law ha' hb, integral_law ha hb]
  have e : (∫ t in Ioo (0 : ℝ) 1, weight (a + 1) b t * f t) =
      ∫ t in Ioo (0 : ℝ) 1, weight a b t * (t * f t) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [shift_left a b hx]
    ring
  rw [e]
  have h := Z_pos ha hb
  have k := Z_pos ha' hb
  field_simp
  nlinarith [congrArg (fun x => x * ∫ t in Ioo (0 : ℝ) 1,
    weight a b t * (t * f t)) hz]

theorem tilt_right (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ t, f t ∂law a (b + 1)) = (a + b) / b * ∫ t, (1 - t) * f t ∂law a b := by
  have hb' : 0 < b + 1 := by linarith
  have hz : (a + b) * Z a (b + 1) = b * Z a b := by
    nlinarith [recurrence ha hb, congrArg (fun x => b * x) (partition ha hb)]
  rw [integral_law ha hb', integral_law ha hb]
  have e : (∫ t in Ioo (0 : ℝ) 1, weight a (b + 1) t * f t) =
      ∫ t in Ioo (0 : ℝ) 1, weight a b t * ((1 - t) * f t) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [shift_right a b hx]
    ring
  rw [e]
  have h := Z_pos ha hb
  have k := Z_pos ha hb'
  field_simp
  nlinarith [congrArg (fun x => x * ∫ t in Ioo (0 : ℝ) 1,
    weight a b t * ((1 - t) * f t)) hz]

theorem mean (ha : 0 < a) (hb : 0 < b) :
    (∫ t, t ∂law a b) = a / (a + b) := by
  have e := tilt_left ha hb (fun _ => 1)
  rw [mass (by linarith) hb] at e
  simp only [mul_one] at e
  field_simp at e ⊢
  nlinarith

theorem second (ha : 0 < a) (hb : 0 < b) :
    (∫ t, t ^ 2 ∂law a b) = a * (a + 1) / ((a + b) * (a + b + 1)) := by
  have e := tilt_left ha hb (fun t => t)
  rw [mean (by linarith) hb] at e
  simp_rw [pow_two]
  have h : 0 < a + b + 1 := by linarith
  field_simp at e ⊢
  nlinarith

theorem bounded_integrable (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ C) : Integrable f (law a b) := by
  haveI := probability ha hb
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [support a b] with x hx
  exact (Real.norm_eq_abs _).trans_le (hC x hx)

variable {d : ℝ}

def base (d a : ℝ) := law a ((d - 1) * a)
def K (d a t : ℝ) := d * ((d * a + 1) * t - a)

theorem large_group (hd : 1 < d) (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ t, f t ∂law (a + 1) ((d - 1) * a)) =
      ∫ t, d * t * f t ∂base d a := by
  rw [tilt_left ha (mul_pos (sub_pos.mpr hd) ha),
    show (a + (d - 1) * a) / a = d by field_simp; ring]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  rfl

theorem singleton_group (hd : 1 < d) (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ t, f t ∂law a ((d - 1) * a + 1)) =
      ∫ t, d * (1 - t) / (d - 1) * f t ∂base d a := by
  have h := sub_pos.mpr hd
  rw [tilt_right ha (mul_pos h ha),
    show (a + (d - 1) * a) / ((d - 1) * a) = d / (d - 1) by field_simp; ring,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem mean_T (hd : 1 < d) (ha : 0 < a) : (∫ t, t ∂base d a) = 1 / d := by
  have hd0 : 0 < d := by linarith
  rw [base, mean ha (mul_pos (sub_pos.mpr hd) ha),
    show a + (d - 1) * a = d * a by ring]
  field_simp
  ring

theorem mean_T_sq (hd : 1 < d) (ha : 0 < a) :
    (∫ t, t ^ 2 ∂base d a) = (a + 1) / (d * (d * a + 1)) := by
  have hd0 : 0 < d := by linarith
  rw [base, second ha (mul_pos (sub_pos.mpr hd) ha),
    show a + (d - 1) * a = d * a by ring]
  field_simp
  ring

theorem kernel_moments (hd : 1 < d) (ha : 0 < a) :
    (∫ t, K d a t ∂base d a) = 1 ∧
    (∫ t, t * K d a t ∂base d a) = 1 ∧
    (∫ t, K d a t ^ 2 ∂base d a) = d * (1 + (d - 1) * a) := by
  have hb := mul_pos (sub_pos.mpr hd) ha
  have hd0 : 0 < d := by linarith
  haveI : IsProbabilityMeasure (base d a) := probability ha hb
  have ht : Integrable (fun t => t) (base d a) :=
    bounded_integrable ha hb measurable_id (C := 1) fun t h => by
      rw [abs_of_pos h.1]; exact h.2.le
  have ht2 : Integrable (fun t => t ^ 2) (base d a) :=
    bounded_integrable ha hb (measurable_id.pow_const (2 : ℕ)) (C := 1) fun t h => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [h.1, h.2]
  have hk : Integrable (K d a) (base d a) :=
    ((ht.const_mul (d * a + 1)).sub (integrable_const a)).const_mul d
  have ek : (∫ t, K d a t ∂base d a) = 1 := by
    unfold K
    rw [integral_const_mul, integral_sub (ht.const_mul _) (integrable_const _),
      integral_const_mul, mean_T hd ha, integral_const]
    simp
    field_simp
  have e : (fun t => t * K d a t) =
      fun t => d * ((d * a + 1) * t ^ 2 - a * t) := by
    funext t
    unfold K
    ring
  have htk : Integrable (fun t => t * K d a t) (base d a) := by
    rw [e]
    exact ((ht2.const_mul _).sub (ht.const_mul _)).const_mul _
  have etk : (∫ t, t * K d a t ∂base d a) = 1 := by
    rw [e, integral_const_mul, integral_sub (ht2.const_mul _) (ht.const_mul _),
      integral_const_mul, integral_const_mul, mean_T_sq hd ha, mean_T hd ha]
    field_simp
    ring
  refine ⟨ek, etk, ?_⟩
  have e2 : (fun t => K d a t ^ 2) =
      fun t => d * ((d * a + 1) * (t * K d a t) - a * K d a t) := by
    funext t
    unfold K
    ring
  rw [e2, integral_const_mul, integral_sub (htk.const_mul _) (hk.const_mul _),
    integral_const_mul, integral_const_mul, etk, ek]
  ring


/-- Marginal of the nonzero groups, tested against a bounded Borel function.
The zero coordinates contribute a separate atom at zero. -/
theorem grouped_marginal (hd : 1 < d) (ha : 0 < a) (j r : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ C) :
    j * (∫ t, f t ∂law (a + 1) ((d - 1) * a)) +
      r * (∫ t, f t ∂law a ((d - 1) * a + 1)) =
    ∫ t, d * (j * t + r / (d - 1) * (1 - t)) * f t ∂base d a := by
  have hb := mul_pos (sub_pos.mpr hd) ha
  have ht : Integrable (fun t => t * f t) (base d a) := by
    apply bounded_integrable ha hb (measurable_id.mul hf) (C := C)
    intro t h
    rw [id_eq, abs_mul, abs_of_pos h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2.le).trans (hC t h)
  have hu : Integrable (fun t => (1 - t) * f t) (base d a) := by
    apply bounded_integrable ha hb ((measurable_const.sub measurable_id).mul hf) (C := C)
    intro t h
    rw [id_eq, abs_mul, abs_of_pos (sub_pos.mpr h.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h.1.le)).trans (hC t h)
  have hl : Integrable (fun t => d * t * f t) (base d a) := by
    simp_rw [mul_assoc]
    exact ht.const_mul _
  have hr : Integrable (fun t => d * (1 - t) / (d - 1) * f t) (base d a) := by
    have e : (fun t => d * (1 - t) / (d - 1) * f t) =
        fun t => d / (d - 1) * ((1 - t) * f t) := by funext t; ring
    rw [e]
    exact hu.const_mul _
  rw [large_group hd ha, singleton_group hd ha, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hl.const_mul j) (hr.const_mul r)]
  apply integral_congr_ae
  filter_upwards with t
  ring

end ProjectiveMomentLifting.Beta
