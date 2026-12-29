import ProjectiveMomentLifting.SignalShape

noncomputable section
namespace ProjectiveMomentLifting.Signal
open MeasureTheory Set
set_option maxHeartbeats 1200000

def J (x : ℝ) := (Iio x).indicator (fun _ => (1:ℝ))
def F (μ : Measure ℝ) (x : ℝ) := ∫ t, J x t ∂μ
def G (μ : Measure ℝ) (x : ℝ) := ∫ t, t*J x t ∂μ

theorem J_one {x t : ℝ} (h : t < x) : J x t = 1 := indicator_of_mem (show t ∈ Iio x from h) _
theorem J_zero {x t : ℝ} (h : x ≤ t) : J x t = 0 :=
  indicator_of_not_mem (show t ∉ Iio x from not_lt.mpr h) _

theorem trunc {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ≤ 1)
    (f : ℝ → ℝ) :
    (∫ t, f t*J x t ∂Beta.law a b) =
      (∫ t in Ioo (0:ℝ) x, Beta.weight a b t*f t)/Beta.Z a b := by
  rw [Beta.integral_law ha hb]
  have e : (fun t => Beta.weight a b t*(f t*J x t)) =
      (Iio x).indicator (fun t => Beta.weight a b t*f t) := by
    funext t
    by_cases h : t < x
    · rw [J_one h,indicator_of_mem (show t ∈ Iio x from h),mul_one]
    · rw [J_zero (le_of_not_gt h),indicator_of_not_mem (show t ∉ Iio x from h),mul_zero,mul_zero]
  have i : Ioo (0:ℝ) 1 ∩ Iio x = Ioo 0 x := by
    ext t
    simp only [mem_inter_iff,mem_Ioo,mem_Iio]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le hx⟩,h.2⟩⟩
  rw [e,setIntegral_indicator measurableSet_Iio,i]

theorem F_eq {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ≤ 1) :
    F (Beta.law a b) x = (∫ t in Ioo (0:ℝ) x, Beta.weight a b t)/Beta.Z a b := by
  simpa [F] using trunc ha hb hx (fun _ => 1)

theorem lower {a b : ℝ} (h : a < b) (t : ℝ) :
    J a t + J (1-b) t - 1 ≤ wave a b t := by
  have u : J a t ≤ ramp a b t := by
    by_cases k : t < a
    · rw [J_one k,ramp_full h k.le]
    · rw [J_zero (le_of_not_gt k)]
      exact ramp_nn _ _ _
  have v : ramp a b (1-t) ≤ 1-J (1-b) t := by
    by_cases k : t < 1-b
    · rw [J_one k,ramp_zero h (by linarith),sub_self]
    · rw [J_zero (le_of_not_gt k),sub_zero]
      exact ramp_le _ _ _
  unfold wave
  linarith

theorem upper {a b : ℝ} (h : a < b) (t : ℝ) :
    wave a b t ≤ J b t + J (1-a) t - 1 := by
  have u : ramp a b t ≤ J b t := by
    by_cases k : t < b
    · rw [J_one k]
      exact ramp_le _ _ _
    · rw [J_zero (le_of_not_gt k),ramp_zero h (le_of_not_gt k)]
  have v : 1-J (1-a) t ≤ ramp a b (1-t) := by
    by_cases k : t < 1-a
    · rw [J_one k,sub_self]
      exact ramp_nn _ _ _
    · rw [J_zero (le_of_not_gt k),ramp_full h (by linarith),sub_zero]
  unfold wave
  linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
def Supported (μ : Measure ℝ) := ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1

theorem time_int (hs : Supported μ) : Integrable (fun t => t) μ := by
  apply (integrable_const (1:ℝ)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [hs] with t ht
  rw [Real.norm_eq_abs,id_eq,abs_of_pos ht.1]
  exact ht.2.le

theorem cut_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (J x) μ :=
  (integrable_const _).indicator measurableSet_Iio

theorem first_int (hs : Supported μ) (x : ℝ) :
    Integrable (fun t => t*J x t) μ := by
  have e : (fun t => t*J x t) = (Iio x).indicator (fun t => t) := by
    funext t
    by_cases h : t < x
    · rw [J_one h,indicator_of_mem (show t ∈ Iio x from h),mul_one]
    · rw [J_zero (le_of_not_gt h),indicator_of_not_mem (show t ∉ Iio x from h),mul_zero]
  rw [e]
  exact (time_int hs).indicator measurableSet_Iio

theorem wave_int (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (h : a < b) :
    Integrable (wave a b) μ := by
  apply (integrable_const (1:ℝ)).mono' (wave_cont h).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith [wave_flip a b t,wave_le a b (1-t)],wave_le a b t⟩

theorem product_int (hs : Supported μ) {a b : ℝ} (h : a < b) :
    Integrable (fun t => t*wave a b t) μ := by
  apply (wave_int μ h).norm.mono' (continuous_id.mul (wave_cont h)).aestronglyMeasurable
  filter_upwards [hs] with t ht
  rw [norm_mul,Real.norm_eq_abs,id_eq,abs_of_pos ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le

end ProjectiveMomentLifting.Signal
