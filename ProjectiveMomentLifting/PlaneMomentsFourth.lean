import ProjectiveMomentLifting.PlaneMomentsSpeed

/-! A fourth-moment inequality for a random rotation representation.
The input laws concern position, velocity, and one-dimensional projections. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ γ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
local notation "ip" => @inner 𝕜 E _

def velocity (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (μ : Measure E)
    (i : ℕ) (z : E × E) := ∫ x, slope 𝕜 i z.1 z.2 x ∂μ

theorem product_fourth {d : ℝ} (hd : 0 < d)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hiso : ∀ v : E, ‖v‖ = 1 → d*(∫ x, height 𝕜 x v ∂μ) = 1)
    {i : ℕ} (hi : 1 ≤ i) {a : ℝ}
    (hγ : ∀ w : E, (∫ v, RCLike.re (ip w v)^4 ∂γ) = 3*‖w‖^4)
    (hm : ∀ x : E, ‖x‖ = 1 →
      (∫ g, height 𝕜 x g ^ (4*i-2) ∂γ) = radial a (4*i-2))
    (hx : Integrable (fun z : E × E => height 𝕜 z.2 z.1 ^ (4*i-2)) (γ.prod μ))
    (hv : Integrable (fun z => velocity 𝕜 μ i z ^ 4) (γ.prod γ)) :
    d^2 * (∫ z, velocity 𝕜 μ i z ^ 4 ∂γ.prod γ) ≤ 3 * radial a (4*i-2) := by
  have he : (∫ g, ∫ x, height 𝕜 x g ^ (4*i-2) ∂μ ∂γ) = radial a (4*i-2) := by
    rw [integral_integral_swap (f := fun g x => height 𝕜 x g ^ (4*i-2)) hx]
    calc
      _ = ∫ _ : E, radial a (4*i-2) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hs] with x h
        exact hm x h
      _ = _ := by simp
  rw [integral_prod _ hv,← he,← integral_const_mul,← integral_const_mul]
  exact integral_mono (hv.integral_prod_left.const_mul _) (hx.integral_prod_left.const_mul _)
    (speed_fourth hd hs hiso hi hγ)

theorem scale_fourth {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    {i : ℕ} (hi : 1 ≤ i) :
    (-(Real.pi/2)*(2*i/radial a i))^4 * (3*radial a (4*i-2)) ≤
      (5*(i:ℝ)*8^i)^4 := by
  have hr (n : ℕ) : 0 < radial a n :=
    lt_of_lt_of_le (by exact_mod_cast Nat.factorial_pos n) (radial_bounds ha ha' n).1
  have he : radial a (4*i-2) ≤ radial a (4*i-1) := by
    rw [show 4*i-1 = 4*i-2+1 by omega,radial]
    exact le_mul_of_one_le_right (hr _).le (by linarith [Nat.cast_nonneg (α := ℝ) (4*i-2)])
  have h := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
    (radial_ratio ha ha' hi)
  have ht := mul_le_mul angular_constant h
    (mul_nonneg (by norm_num) (hr _).le) (by norm_num)
  have H := mul_le_mul_of_nonneg_right ht (show 0 ≤ (i:ℝ)^4 by positivity)
  have hri := hr i
  rw [mul_pow,div_pow,← mul_div_assoc,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).2
  linarith

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {ρ : Measure Y} [IsProbabilityMeasure ρ]
  {τ : Measure Z}

theorem transport_fourth {T : Y × Ω → Z} (hT : MeasurePreserving T (ρ.prod ν) τ)
    {F : Z → ℝ} (hf : Integrable F τ) (h₄ : Integrable (fun z => F z ^ 4) τ)
    {ψ : Y → ℝ} (hp : Integrable (fun y => ψ y ^ 4) ρ)
    {c : ℝ} (he : ∀ᵐ y ∂ρ, ψ y = c * ∫ ω, F (T (y,ω)) ∂ν) :
    (∫ y, ψ y ^ 4 ∂ρ) ≤ c^4 * ∫ z, F z ^ 4 ∂τ := by
  have hF := hf
  have hQ := h₄
  rw [← hT.map_eq] at hF hQ
  have hi := (integrable_map_measure hF.aestronglyMeasurable hT.measurable.aemeasurable).mp hF
  have hj := (integrable_map_measure hQ.aestronglyMeasurable hT.measurable.aemeasurable).mp hQ
  rw [← hT.map_eq,integral_map hT.measurable.aemeasurable hQ.aestronglyMeasurable]
  change _ ≤ c^4 * ∫ z, ((fun w => F w ^ 4) ∘ T) z ∂ρ.prod ν
  rw [integral_prod _ hj,← integral_const_mul]
  apply integral_mono_ae hp (hj.integral_prod_left.const_mul _)
  filter_upwards [he,hi.prod_right_ae,hj.prod_right_ae] with y hy hy₁ hy₄
  rw [hy,mul_pow]
  exact mul_le_mul_of_nonneg_left (fourth_average hy₁ hy₄) (by positivity)

theorem fourth {d : ℝ} (hd : 0 < d)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hiso : ∀ v : E, ‖v‖ = 1 → d*(∫ x, height 𝕜 x v ∂μ) = 1)
    {i : ℕ} (hi : 1 ≤ i) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    (hγ : ∀ w : E, (∫ v, RCLike.re (ip w v)^4 ∂γ) = 3*‖w‖^4)
    (hm : ∀ x : E, ‖x‖ = 1 →
      (∫ g, height 𝕜 x g ^ (4*i-2) ∂γ) = radial a (4*i-2))
    (hx : Integrable (fun z : E × E => height 𝕜 z.2 z.1 ^ (4*i-2)) (γ.prod μ))
    (hv : Integrable (fun z => velocity 𝕜 μ i z ^ 4) (γ.prod γ))
    (hv₁ : Integrable (velocity 𝕜 μ i) (γ.prod γ))
    {T : Y × Ω → E × E} (hT : MeasurePreserving T (ρ.prod ν) (γ.prod γ))
    {ψ : Y → ℝ} (hp : Integrable (fun y => ψ y ^ 4) ρ)
    (he : ∀ᵐ y ∂ρ, ψ y = -(Real.pi/2)*(2*i/radial a i) *
      ∫ ω, velocity 𝕜 μ i (T (y,ω)) ∂ν) :
    d^2 * (∫ y, ψ y ^ 4 ∂ρ) ≤ (5*(i:ℝ)*8^i)^4 := by
  have ht := transport_fourth hT hv₁ hv hp he
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg d)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (product_fourth hd hs hiso hi hγ hm hx hv)
    (by positivity)).trans (scale_fourth ha ha' hi)

end ProjectiveMomentLifting.PlaneMoments
