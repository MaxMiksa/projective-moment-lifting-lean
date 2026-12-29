import ProjectiveMomentLifting.TripleFinite
import ProjectiveMomentLifting.TripleComplex

namespace ProjectiveMomentLifting.Triple
open MeasureTheory Haar
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1500000

noncomputable def residual (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    (μ : Measure E) (f : E → ℝ) (l : ℝ) (x : E) :=
  f x - 3*l*(∫ y, height 𝕜 x y * f y ∂μ) + l*(∫ y, f y ∂μ)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem average {μ : Measure E} [IsProbabilityMeasure μ] (hs : ∀ᵐ y ∂μ, ‖y‖ = 1)
    {ι : Type} [Fintype ι] (x : ι → E) (w : ι → ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (iso : ∀ y, ‖y‖ = 1 →
      ∑ i, w i * ‖⟪x i,y⟫_𝕜‖^2 = (∑ i, w i)/3)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) (l : ℝ) :
    ∑ i, w i * residual 𝕜 μ f l (x i) = ∑ i, w i * f (x i) := by
  have hi (i) : Integrable (fun y => height 𝕜 (x i) y * f y) μ := by
    apply (integrable_const C).mono' ((height_cont (𝕜 := 𝕜) (x i)).measurable.mul hf).aestronglyMeasurable
    filter_upwards [hs] with y hy
    have h := height_mem (𝕜 := 𝕜) (hx i) hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (hb y)
  have eq : ∑ i, w i * (∫ y, height 𝕜 (x i) y * f y ∂μ) =
      ((∑ i, w i)/3)*(∫ y, f y ∂μ) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum _ (fun i _ => (hi i).const_mul (w i))]
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    simp only [← mul_assoc,← Finset.sum_mul,height,iso y hy]
  have e (i) : w i * residual 𝕜 μ f l (x i) = w i*f (x i) -
      3*l*(w i*(∫ y, height 𝕜 (x i) y * f y ∂μ)) + w i*(l*(∫ y, f y ∂μ)) := by
    unfold residual
    ring
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,eq]
  ring

theorem estimate (b : OrthonormalBasis (Fin 3) 𝕜 E)
    {μ : Measure E} [IsProbabilityMeasure μ] (hs : ∀ᵐ y ∂μ, ‖y‖ = 1)
    {ι : Type} [Fintype ι] (x : ι → E) (w : ι → ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (hw : ∀ i, 0 < w i) (hm : ∑ i, w i = 1)
    (iso : ∀ y, ‖y‖ = 1 → ∑ i, w i * ‖⟪x i,y⟫_𝕜‖^2 = 1/3)
    {f : E → ℝ} (hf : Measurable f) {C B : ℝ} (hb : ∀ y, |f y| ≤ C)
    (hr : ∀ u : OrthonormalBasis (Fin 3) 𝕜 E, |∑ i, f (u i)| ≤ B)
    {l D c K : ℝ} (hk : 6 ≤ K) (hc : 2+3*c ≤ K) (hD : 0 ≤ D)
    (hl : ∀ x, ‖x‖ = 1 → -5*B/3-(c+1/3)*D ≤ residual 𝕜 μ f l x)
    (hu : ∀ x, ‖x‖ = 1 → residual 𝕜 μ f l x ≤ 13*B/3-D/3) :
    3*(∑ i, w i * f (x i)) ≤ (13-4/K)*B := by
  let g := residual 𝕜 μ f l
  have hg (u : OrthonormalBasis (Fin 3) 𝕜 E) : |∑ i, g (u i)| ≤ B := by
    have eq := average hs u (fun _ => 1) u.norm_eq_one (fun y hy => by
      simpa [hy] using u.sum_sq_norm_inner y) hf hb l
    simp only [one_mul] at eq
    unfold g
    rw [eq]
    exact hr u
  have eq := average hs x w hx (fun y hy => by rw [hm]; exact iso y hy) hf hb l
  have e := finite b x w hx hw hm iso hg hl hu
  change 4*B-(2+3*c)*D ≤ 18*(13*B/3-D/3-∑ i, w i * residual 𝕜 μ f l (x i)) at e
  rw [eq] at e
  have z := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hu _ (hx i)) (hw i).le)
  rw [← Finset.sum_mul,hm,one_mul,eq] at z
  have kp : 0 < K := by linarith
  apply le_of_mul_le_mul_left _ kp
  rw [← mul_assoc K _ B,mul_sub K, mul_div_cancel₀ _ kp.ne']
  linarith only [e,mul_le_mul_of_nonneg_right hc hD,
    mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr z)]

end ProjectiveMomentLifting.Triple
