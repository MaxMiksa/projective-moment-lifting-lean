import ProjectiveMomentLifting.PlaneMoments

/-! A fourth-moment estimate and a disjoint-pair budget imply the
correlation bound with the dimension exponent five quarters. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneBudget
open MeasureTheory

theorem young {h x B : ℝ} (hh : |h| ≤ 2*B) :
    |h*x| ≤ 2/3 * |h| + B*x^4 := by
  have he : |x| ≤ 2/3 + x^4/2 := by
    have h₁ := sq_nonneg (|x|^2-2/3)
    rw [sq_abs] at h₁
    have h₂ := sq_nonneg (|x|-3/4)
    rw [sub_sq,sq_abs] at h₂
    linarith
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg h),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ x^4 by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem normalized {h x : Ω → ℝ} {B d : ℝ} (hd : 0 < d)
    (hm : Measurable h) (hh : ∀ t, |h t| ≤ 2*B)
    (h₁ : d * (∫ t, |h t| ∂μ) ≤ 6*B)
    (hxm : Measurable x)
    (hx : Integrable (fun t => x t ^ 4) μ)
    (h₄ : d * (∫ t, x t ^ 4 ∂μ) ≤ 1) :
    d * |∫ t, h t * x t ∂μ| ≤ 5*B := by
  have hh' : Integrable h μ :=
    (integrable_const (2*B)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (hh t))
  have hB : 0 ≤ B := by
    have hpos : 0 ≤ ∫ t, |h t| ∂μ := integral_nonneg fun _ => abs_nonneg _
    linarith [mul_nonneg hd.le hpos]
  have hmaj := ((hh'.abs).const_mul (2/3)).add (hx.const_mul B)
  have hi : Integrable (fun t => h t * x t) μ :=
    hmaj.mono' (hm.mul hxm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (young (hh t)))
  have he := integral_mono hi.abs hmaj (fun t => young (x := x t) (hh t))
  simp only [Pi.add_apply,integral_add ((hh'.abs).const_mul (2/3)) (hx.const_mul B),
    integral_const_mul] at he
  have ht : |∫ t, h t * x t ∂μ| ≤ _ := abs_integral_le_integral_abs.trans he
  linarith [mul_le_mul_of_nonneg_left ht hd.le,mul_le_mul_of_nonneg_left h₄ hB]

theorem correlation {h ψ : Ω → ℝ} {B d A : ℝ} (hd : 0 < d) (ha : 0 < A)
    (hm : Measurable h) (hh : ∀ t, |h t| ≤ 2*B)
    (h₁ : d * (∫ t, |h t| ∂μ) ≤ 6*B)
    (hψ : Measurable ψ)
    (hi : Integrable (fun t => ψ t ^ 4) μ)
    (h₄ : d^2 * (∫ t, ψ t ^ 4 ∂μ) ≤ A^4) :
    |∫ t, h t * ψ t ∂μ| ≤ 5*A*(B / d^(5/4:ℝ)) := by
  let c := d^(1/4:ℝ) / A
  have hc : 0 < c := by unfold c; positivity
  have hc4 : c^4 = d / A^4 := by
    unfold c
    rw [div_pow,← Real.rpow_mul_natCast hd.le]
    norm_num
  have hx : Integrable (fun t => (c*ψ t)^4) μ := by
    simp_rw [mul_pow]
    exact hi.const_mul _
  have hx4 : d * (∫ t, (c*ψ t)^4 ∂μ) ≤ 1 := by
    simp_rw [mul_pow,integral_const_mul,hc4]
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hn := normalized (x := fun t => c*ψ t) hd hm hh h₁ (measurable_const.mul hψ) hx hx4
  simp_rw [mul_left_comm (h _) c,integral_const_mul,abs_mul,abs_of_pos hc] at hn
  rw [show d^(5/4:ℝ) = d*d^(1/4:ℝ) by
    rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add hd,Real.rpow_one]]
  unfold c at hn
  field_simp at hn ⊢
  rw [div_le_iff₀ ha] at hn
  rw [le_div_iff₀ (by positivity)]
  linarith

end ProjectiveMomentLifting.PlaneBudget
