import ProjectiveMomentLifting.HigherLiftFields

/-! The smooth remainder has a countably additive lift of its own.
The two marginals are represented by the positive and negative parts
of its density before passing to the rank-one projector. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open PlaneMoments Anchor
open scoped BoundedContinuousFunction
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

variable (𝕜) in
def remainder (p : Plan) (μ : Measure E) (y : E) :=
  p.k * wave 𝕜 p μ p.j 0 y + p.r * wave 𝕜 p μ 0 p.j y

def errorCost (p : Plan) :=
  ((p.k:ℝ)+2*p.r)*128^p.j / (p.d:ℝ)^(5/4:ℝ)

omit [CompleteSpace E] in
theorem remainder_meas (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (remainder 𝕜 p μ) :=
  (measurable_const.mul (wave_meas p μ p.j 0)).add (measurable_const.mul (wave_meas p μ 0 p.j))

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [BorelSpace E] in
theorem remainder_bound (hs : ∀ᵐ r ∂μ, ‖r‖ = 1) (y : E) (hy : ‖y‖ = 1) :
    |remainder 𝕜 p μ y| ≤ p.k * (1/mass p p.j 0 + 1) + p.r * (1/mass p 0 p.j + 1) := by
  unfold remainder
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (wave_bound p hs _ _ y hy) (Nat.cast_nonneg _)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (wave_bound p hs _ _ y hy) (Nat.cast_nonneg _)

include b in
theorem remainder_test (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ)) (h : Correlation 𝕜 E p)
    (ha : ‖a‖ = 1) (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hi : ∀ y : E, ‖y‖ = 1 → (p.d:ℝ)*(∫ x, height 𝕜 x y ∂μ) = 1)
    (hf : Measurable f) (hp : Phase f 𝕜) (hc : ∀ y, |f y| ≤ C)
    (hB : 0 ≤ B) (hr : ∀ u : OrthonormalBasis (Fin p.d) 𝕜 E, |∑ i, f (u i)| ≤ B) :
    |∫ y, f y * remainder 𝕜 p μ y ∂sphere 𝕜 a| ≤ errorCost p * B := by
  have hd : 2 ≤ Module.finrank 𝕜 E := by
    rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin];have := dim p;omega
  obtain ⟨w,hw,ho⟩ := perpendicular (𝕜 := 𝕜) hd ha
  have hm := measurable_test (𝕜 := 𝕜) a w μ hf
  have hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, |test 𝕜 a w μ f t| ≤ C := fun t _ => test_bound a w hc t
  obtain ⟨h₀,h₁⟩ := initial p b hn ha hw ho hs hi hf hp hc
  obtain ⟨hu,hv⟩ := PlaneMoments.estimate p (shape_lower p) hm hb
    (u := B/(p.d:ℝ)^(5/4:ℝ)) (by positivity) h₀ h₁
    (h a w ha hw ho μ inferInstance hs hi f hf hp ⟨C,hc⟩ B hB hr)
  have hj (k l : ℕ) : Integrable (fun y => f y * wave 𝕜 p μ k l y) (sphere 𝕜 a) := by
    apply (integrable_const (C*(1/mass p k l + 1))).mono'
      (hf.mul (wave_meas p μ k l)).aestronglyMeasurable
    filter_upwards [Haar.support (𝕜 := 𝕜) ha] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hc _) (wave_bound p hs _ _ y hy) (abs_nonneg _) ((abs_nonneg _).trans (hc y))
  have e (y : E) : f y * remainder 𝕜 p μ y =
      p.k * (f y * wave 𝕜 p μ p.j 0 y) + p.r * (f y * wave 𝕜 p μ 0 p.j y) := by
    unfold remainder;ring
  simp_rw [e]
  rw [integral_add ((hj _ _).const_mul _) ((hj _ _).const_mul _),integral_const_mul,
    integral_const_mul,wave_integral p b hn ha hw ho hs hf hp hc,wave_integral p b hn ha hw ho hs hf hp hc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (p.r:ℝ),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.k),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.r)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p.k))
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg p.r))).trans_eq ?_
  unfold errorCost
  ring

section Parts
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} [IsProbabilityMeasure ν] {g : X → ℝ} {P : X → Y}

def part (ν : Measure X) (P : X → Y) (g : X → ℝ) :=
  (ν.withDensity (fun x => ENNReal.ofReal (g x))).map P

theorem part_finite (P : X → Y) (hb : ∀ᵐ x ∂ν, |g x| ≤ B) : IsFiniteMeasure (part ν P g) := by
  haveI : IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (g x))) := by
    apply isFiniteMeasure_withDensity
    have h : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≤ ∫⁻ _x, ENNReal.ofReal B ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hb] with x hx
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hx)
    exact ne_top_of_le_ne_top (by simp) h
  unfold part
  infer_instance

theorem part_integral (hP : Measurable P) (hg : Measurable g)
    (hb : ∀ᵐ x ∂ν, |g x| ≤ B) {F : Y → ℝ} (hf : Measurable F) (hc : ∀ y, |F y| ≤ C) :
    (∫ y, F y ∂part ν P g) - (∫ y, F y ∂part ν P (fun x => -g x)) = ∫ x, F (P x) * g x ∂ν := by
  have hi {u : X → ℝ} (hu : Measurable u) (h : ∀ᵐ x ∂ν, |u x| ≤ B) :
      Integrable (fun x => max (u x) 0 * F (P x)) ν := by
    apply (integrable_const (B*C)).mono'
      (((hu.max measurable_const).mul (hf.comp hP)).aestronglyMeasurable)
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le ((le_abs_self _).trans hx) ((abs_nonneg _).trans hx))
      (hc _) (abs_nonneg _) ((abs_nonneg _).trans hx)
  have e {u : X → ℝ} (hu : Measurable u) :
      (∫ y, F y ∂part ν P u) = ∫ x, max (u x) 0 * F (P x) ∂ν := by
    rw [part,integral_map hP.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  rw [e hg,e hg.neg,← integral_sub (hi hg hb) (hi hg.neg (by simpa using hb))]
  apply integral_congr_ae
  filter_upwards with x
  rcases le_total (g x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)];ring
end Parts


set_option maxHeartbeats 1000000 in
theorem remainder_lift (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ)) (h : Correlation 𝕜 E p)
    (ha : ‖a‖ = 1) (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hi : ∀ y : E, ‖y‖ = 1 → (p.d:ℝ)*(∫ x, height 𝕜 x y ∂μ) = 1) :
    let P := normalized (p := grouped p) b
    Prices.Lifts (frame (p := grouped p) b)
      (part (sphere 𝕜 a) P (remainder 𝕜 p μ))
      (part (sphere 𝕜 a) P (fun x => -remainder 𝕜 p μ x)) (errorCost p) := by
  letI := FiniteDimensional.proper 𝕜 E
  let q := grouped p
  let P := normalized (p := q) b
  have hb := (Haar.support (𝕜 := 𝕜) ha).mono fun y hy => remainder_bound (𝕜 := 𝕜) p hs y hy
  haveI := part_finite P hb
  haveI := part_finite P (g := fun x => -remainder 𝕜 p μ x)
    (hb.mono fun x hx => by rw [abs_neg];exact hx)
  apply Prices.existence _ _ _ (frame_cont (p := q) b) (by unfold errorCost; positivity)
  intro F
  have hF (x) : |F x| ≤ ‖F‖ := (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)
  have hP := normalized_meas (p := q) b
  have hp : Phase (F ∘ P) 𝕜 := by
    intro c hc x
    simp only [Function.comp_apply,P,normalized_smul (p := q) b x c (norm_ne_zero_iff.mp (by rw [hc];norm_num))]
  have hr (c : OrthonormalBasis (Fin q.d) 𝕜 E) :
      |∑ i, (F ∘ P) (c i)| ≤ ‖Prices.columnSum (frame (p := q) b) (frame_cont (p := q) b) F‖ := by
    obtain ⟨u,he⟩ := all_columns (p := q) b c
    simp_rw [← he,P,Function.comp_apply,normalized_unit]
    exact (Real.norm_eq_abs _).symm.trans_le
      ((Prices.columnSum (frame (p := q) b) (frame_cont (p := q) b) F).norm_coe_le_norm u)
  exact (congrArg abs (part_integral hP (remainder_meas (𝕜 := 𝕜) p μ) hb
    F.continuous.measurable hF)).trans_le (remainder_test p b hn h ha hs hi
      (F.continuous.measurable.comp hP) hp (fun x => hF _) (norm_nonneg _) hr)

end ProjectiveMomentLifting.HigherLift
