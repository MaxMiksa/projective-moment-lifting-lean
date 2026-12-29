import ProjectiveMomentLifting.SignalCuts

noncomputable section
namespace ProjectiveMomentLifting.Signal
open MeasureTheory Set
set_option maxHeartbeats 1200000

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def mean (μ : Measure ℝ) (ψ : ℝ → ℝ) := ∫ t, ψ t ∂μ
def moment (μ : Measure ℝ) (ψ : ℝ → ℝ) := ∫ t, t*ψ t ∂μ

theorem compare {a b : ℝ} (hs : Supported μ) (h : a < b) :
    F μ a + F μ (1-b) - 1 ≤ mean μ (wave a b) ∧
    mean μ (wave a b) ≤ F μ b + F μ (1-a) - 1 ∧
    G μ a + G μ (1-b) - (∫ t, t ∂μ) ≤ moment μ (wave a b) ∧
    moment μ (wave a b) ≤ G μ b + G μ (1-a) - (∫ t, t ∂μ) := by
  have i (x y : ℝ) : Integrable (fun t => J x t + J y t - 1) μ :=
    ((cut_int μ x).add (cut_int μ y)).sub (integrable_const _)
  have j (x y : ℝ) : Integrable (fun t => t*J x t + t*J y t - t) μ :=
    ((first_int hs x).add (first_int hs y)).sub (time_int hs)
  have u (x y : ℝ) : F μ x + F μ y - 1 = ∫ t, J x t + J y t - 1 ∂μ := by
    rw [integral_sub (show Integrable (fun t => J x t+J y t) μ from
      (cut_int μ x).add (cut_int μ y)) (integrable_const _),
      integral_add (cut_int μ x) (cut_int μ y)]
    simp [F,Measure.real]
  have v (x y : ℝ) : G μ x + G μ y - (∫ t, t ∂μ) = ∫ t, t*J x t + t*J y t - t ∂μ := by
    rw [integral_sub (show Integrable (fun t => t*J x t+t*J y t) μ from
      (first_int hs x).add (first_int hs y)) (time_int hs),
      integral_add (first_int hs x) (first_int hs y)]
    rfl
  rw [u,u,v,v]
  refine ⟨integral_mono (i _ _) (wave_int μ h) (lower h),
    integral_mono (wave_int μ h) (i _ _) (upper h),
    integral_mono_ae (j _ _) (product_int hs h) ?_,
    integral_mono_ae (product_int hs h) (j _ _) ?_⟩
  · filter_upwards [hs] with t ht
    simpa only [mul_sub,mul_add,mul_one] using mul_le_mul_of_nonneg_left (lower h t) ht.1.le
  · filter_upwards [hs] with t ht
    simpa only [mul_sub,mul_add,mul_one] using mul_le_mul_of_nonneg_left (upper h t) ht.1.le

theorem abs_formula (hs : Supported μ) (p q x : ℝ) (hp : 0 < p) (he : p*x = q) :
    (∫ t, |p*t-q| ∂μ) = p*(∫ t, t ∂μ)-q - 2*(p*G μ x-q*F μ x) := by
  have e : (fun t => |p*t-q|) = fun t => (p*t-q) - 2*(p*(t*J x t)-q*J x t) := by
    funext t
    by_cases h : t < x
    · rw [J_one h,abs_of_neg (by nlinarith : p*t-q < 0)]
      ring
    · rw [J_zero (le_of_not_gt h),abs_of_nonneg (by nlinarith : 0 ≤ p*t-q)]
      ring
  have k : Integrable (fun t => p*t-q) μ :=
    ((time_int hs).const_mul p).sub (integrable_const _)
  have l : Integrable (fun t => p*(t*J x t)-q*J x t) μ :=
    ((first_int hs x).const_mul p).sub ((cut_int μ x).const_mul q)
  rw [e,integral_sub k (l.const_mul 2),integral_const_mul,
    integral_sub ((time_int hs).const_mul p) (integrable_const _),
    integral_sub ((first_int hs x).const_mul p) ((cut_int μ x).const_mul q)]
  simp [integral_const_mul,Measure.real,F,G]
  exact integral_const_mul p (fun t => t)

theorem affine_formula (hs : Supported μ) {a b : ℝ} (h : a < b) (p q : ℝ) :
    (∫ t, (p*t+q)*wave a b t ∂μ) =
      p*moment μ (wave a b)+q*mean μ (wave a b) := by
  simp_rw [add_mul,mul_assoc]
  rw [integral_add ((product_int hs h).const_mul p) ((wave_int μ h).const_mul q),
    integral_const_mul,integral_const_mul]
  rfl

end ProjectiveMomentLifting.Signal
