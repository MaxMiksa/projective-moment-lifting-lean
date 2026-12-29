import ProjectiveMomentLifting.CompressionAxis

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open MeasureTheory Real Sampling

private lemma priced_error {d a k t : ℝ} (hd : 8 ≤ d) (ha : 1/2 ≤ a)
    (hk : 16 ≤ k) (ht : 0 ≤ t) :
    |price d a k t| * (24*(1/d+t/k)) ≤
      24*√k + (36/(d^2*√k)) * (price d a k t)^2 := by
  let p := price d a k t
  have hd' : 0 < d := by linarith
  have hk' : 0 < k := by linarith
  have hs : 4 ≤ √k := by rw [Real.le_sqrt (by norm_num) hk'.le]; norm_num; exact hk
  have ht' : d^2*t ≤ d*k + 2*|p| := by
    have hl : a * (d^2*t - d*k) ≤ |p| := by
      apply le_trans _ (le_abs_self p)
      unfold p price
      nlinarith only [mul_nonneg hd'.le ht]
    by_cases h : d^2*t ≤ d*k
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    nlinarith only [hl,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (le_of_not_ge h))]
  have ht'' : 1/d + t/k ≤ 2/d + 2*|p|/(k*d^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < k*d^2 by positivity)
    have h0 : k*d^2*(1/d+t/k) = k*d + t*d^2 := by field_simp; ring
    have h1 : k*d^2*(2/d+2*|p|/(k*d^2)) = 2*k*d + 2*|p| := by field_simp; ring
    rw [h0,h1]
    linarith only [ht']
  have hy : 48*|p|/d ≤ 24*√k + 24/(d^2*√k) * p^2 := by
    have h := sq_nonneg (|p|-d*√k)
    rw [sub_sq,sq_abs] at h
    apply le_of_mul_le_mul_left _ (show 0 < d^2*√k by positivity)
    have h0 : d^2*√k*(48*|p|/d) = d*√k*48*|p| := by field_simp; ring
    rw [h0,mul_add,← mul_assoc (d^2*√k) _ (p^2),mul_div_cancel₀ _ (by positivity)]
    linarith only [h]
  have he : 48/(k*d^2) ≤ 12/(d^2*√k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk'' : 4*√k ≤ k := by nlinarith [Real.sq_sqrt hk'.le]
    nlinarith only [mul_le_mul_of_nonneg_right hk'' (sq_nonneg d)]
  calc
    _ ≤ |p| * (24*(2/d+2*|p|/(k*d^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'' (by norm_num)) (abs_nonneg _)
    _ = 48*|p|/d + 48/(k*d^2)*p^2 := by
      rw [← sq_abs p]
      ring
    _ ≤ _ := by
      change _ ≤ 24*√k + (36/(d^2*√k))*p^2
      rw [show (36:ℝ)/(d^2*√k) = 24/(d^2*√k) + 12/(d^2*√k) by ring,
        add_mul,← add_assoc]
      exact add_le_add hy (mul_le_mul_of_nonneg_right he (sq_nonneg p))

private lemma price_cost {d a k : ℝ} (hd : 8 ≤ d) (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    (hk : 16 ≤ k) :
    24*√k + (36/(d^2*√k)) * (d*(d*a+1)*k - d*a*k*k) ≤ 140*√k := by
  have hd' : 0 < d := by linarith
  have hk' : 0 < k := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb : d*(d*a+1)*k - d*a*k*k ≤ 2*d^2*k := by
    have h1 : d*a+1 ≤ 2*d := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hd'.le hk'.le),
      show 0 ≤ d*a*k*k by positivity]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 36/(d^2*√k))) _)
  rw [show 36/(d^2*√k) * (2*d^2*k) = 72*√k by
    field_simp
    nlinarith [Real.sq_sqrt hk'.le]]
  linarith [sqrt_nonneg k]

theorem price_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d a k r : ℝ} (hd : 8 ≤ d) (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hk : 16 ≤ k) (hr : 0 < r)
    {T : Ω → ℝ} (ht : ∀ᵐ y ∂μ, T y ∈ Set.Icc (0:ℝ) 1) (hm : Measurable T)
    (h1 : (∫ y, Sampling.price d a k (T y) ∂μ) = k)
    (h2 : (∫ y, Sampling.price d a k (T y)*T y ∂μ) = k)
    {H : ℝ → ℝ} (hH : AEStronglyMeasurable (fun y => H (T y)) μ)
    (henv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |H t - (H 0 + (H 1-H 0)*t)| ≤ 24*(1/d+t/k)*r) :
    |(∫ y, Sampling.price d a k (T y)*H (T y) ∂μ) - k*H 1| ≤ 140*Real.sqrt k*r := by
  let p := fun y => price d a k (T y)
  have hp : Integrable p μ := by
    by_contra h
    have hzero : (∫ y, p y ∂μ) = 0 := integral_undef h
    change (∫ y, p y ∂μ) = k at h1
    linarith
  have hpt : Integrable (fun y => p y * T y) μ := by
    by_contra h
    have hzero := integral_undef h
    change (∫ y, p y*T y ∂μ) = k at h2
    linarith
  have hsq : (fun y => p y ^ 2) =
      (fun y => d*(d*a+1)*(p y * T y) - d*a*k * p y) := by
    funext y
    unfold p price
    ring
  have hi : Integrable (fun y => p y ^ 2) μ := by
    rw [hsq]
    exact (hpt.const_mul _).sub (hp.const_mul _)
  have hs : (∫ y, p y ^ 2 ∂μ) = d*(d*a+1)*k - d*a*k*k := by
    rw [hsq,integral_sub (hpt.const_mul _) (hp.const_mul _), integral_const_mul,
      integral_const_mul,h2,h1]
  let L := fun y => H 0*p y + (H 1-H 0)*(p y*T y)
  have hl : Integrable L μ := (hp.const_mul _).add (hpt.const_mul _)
  have hl' : (∫ y, L y ∂μ) = k*H 1 := by
    unfold L
    rw [integral_add (hp.const_mul _) (hpt.const_mul _), integral_const_mul,
      integral_const_mul,h1,h2]
    ring
  let U := fun y => (24*√k + 36/(d^2*√k)*p y^2)*r
  have hu : Integrable U μ := ((integrable_const _).add (hi.const_mul _)).mul_const _
  have hcost : (∫ y, U y ∂μ) ≤ 140*√k*r := by
    unfold U
    rw [integral_mul_const, integral_add (integrable_const _) (hi.const_mul _),
      integral_const,integral_const_mul,hs]
    simpa [Measure.real] using mul_le_mul_of_nonneg_right (price_cost hd ha ha' hk) hr.le
  have hb : ∀ᵐ y ∂μ, ‖p y * H (T y) - L y‖ ≤ U y := by
    filter_upwards [ht] with y hy
    rw [Real.norm_eq_abs,show p y * H (T y) - L y =
      p y * (H (T y) - (H 0 + (H 1-H 0)*T y)) by unfold L; ring,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (henv (T y) hy.1 hy.2) (abs_nonneg _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (priced_error hd ha hk hy.1) hr.le
  have hmeas : Measurable p := by unfold p price; fun_prop
  have hres : Integrable (fun y => p y * H (T y) - L y) μ :=
    hu.mono' ((hmeas.aestronglyMeasurable.mul hH).sub hl.aestronglyMeasurable) hb
  have hfin : Integrable (fun y => p y * H (T y)) μ := by
    convert hres.add hl using 1
    funext y
    simp
  change |(∫ y, p y * H (T y) ∂μ) - k*H 1| ≤ _
  rw [← hl',← integral_sub hfin hl,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hu hb).trans hcost

end ProjectiveMomentLifting.LocalFit
