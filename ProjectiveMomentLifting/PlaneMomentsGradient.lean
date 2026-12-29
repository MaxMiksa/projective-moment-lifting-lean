import ProjectiveMomentLifting.OrbitLaw

/-! Isotropy in one direction and a scalar fourth moment suffice to
control the fourth power of the averaged directional derivative. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem fourth_average {f : Ω → ℝ} (hf : Integrable f μ)
    (hp : Integrable (fun x => f x ^ 4) μ) :
    (∫ x, f x ∂μ)^4 ≤ ∫ x, f x ^ 4 ∂μ := by
  let m := ∫ x, f x ∂μ
  have h (x : Ω) : 4*m^3 * f x - 3*m^4 ≤ f x^4 := by
    linarith [mul_nonneg (sq_nonneg (f x-m)) (add_nonneg (sq_nonneg (f x+m))
      (show 0 ≤ 2*m^2 by positivity))]
  have ht := integral_mono ((hf.const_mul (4*m^3)).sub (integrable_const (3*m^4))) hp h
  simp only [Pi.sub_apply,integral_sub (hf.const_mul _) (integrable_const _),
    integral_const_mul] at ht
  simp at ht
  change m^4 ≤ _
  change 4*m^3*m ≤ _ + 3*m^4 at ht
  linarith

theorem directional {U V T : Ω → ℝ} {d : ℝ} (hd : 0 < d)
    (hi : Integrable T μ) (hu : Integrable (fun x => U x ^ 2) μ)
    (hu4 : Integrable (fun x => U x ^ 4) μ) (hv : Integrable (fun x => V x ^ 2) μ)
    (hiso : d * (∫ x, V x ^ 2 ∂μ) = 1)
    (h : ∀ᵐ x ∂μ, |T x| ≤ |U x * V x|) :
    d^2 * (∫ x, T x ∂μ)^4 ≤ ∫ x, U x ^ 4 ∂μ := by
  let m := ∫ x, T x ∂μ
  let c := d*m
  have hs : ∀ᵐ x ∂μ, 2*c * T x ≤ U x ^ 2 + c^2 * V x ^ 2 := by
    filter_upwards [h] with x hx
    calc
      _ ≤ |2*c * T x| := le_abs_self _
      _ ≤ |2*c| * |U x * V x| := by rw [abs_mul]; gcongr
      _ ≤ _ := by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul (U x)]
        have he := sq_nonneg (|U x|-|c| * |V x|)
        rw [sub_sq,mul_pow,sq_abs,sq_abs,sq_abs] at he
        linarith
  have ht := integral_mono_ae (hi.const_mul (2*c)) (hu.add (hv.const_mul (c^2))) hs
  simp only [Pi.add_apply,integral_add hu (hv.const_mul _),integral_const_mul] at ht
  change 2*c*m ≤ (∫ x, U x ^ 2 ∂μ) + c^2*(∫ x, V x ^ 2 ∂μ) at ht
  have hm : d*m^2 ≤ ∫ x, U x ^ 2 ∂μ := by
    unfold c at ht
    linarith [congrArg (fun z => d*m^2*z) hiso]
  have he (x : Ω) : 2*(d*m^2)*U x^2 - (d*m^2)^2 ≤ U x^4 := by
    linarith [sq_nonneg (U x^2-d*m^2)]
  have hr := integral_mono ((hu.const_mul (2*(d*m^2))).sub
    (integrable_const ((d*m^2)^2))) hu4 he
  simp only [Pi.sub_apply,integral_sub (hu.const_mul _) (integrable_const _),
    integral_const_mul] at hr
  simp at hr
  change d^2*m^4 ≤ _
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ d*m^2 by positivity)]

end ProjectiveMomentLifting.PlaneMoments
