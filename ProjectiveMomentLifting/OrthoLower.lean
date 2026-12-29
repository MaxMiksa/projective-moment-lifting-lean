import ProjectiveMomentLifting.OrthoMeasures
import ProjectiveMomentLifting.OrthoDetector

/-! A Borel lower bound for the transport price and exact endpoint prices. -/

noncomputable section
namespace ProjectiveMomentLifting.OrthoLaw
open Quotient OrthoRows MeasureTheory
open scoped BoundedContinuousFunction
variable {K : Type*} [RCLike K] [m : MeasurableSpace K] [bm : BorelSpace K] {d : ℕ}
local instance frameBorel : BorelSpace (Frames K d) :=
  inferInstanceAs (BorelSpace (↥{U : Square K d | Quotient.Basis U}))

variable (β : Measure (Frames K d)) [IsProbabilityMeasure β]
  (j : Fin d) (hflat : ∀ᵐ y ∂β, y.val j = s K d) (hd : 3 ≤ d)

include hflat in
private theorem tail_lower {F : Square K d → ℝ} (hm : Measurable F)
    (hb : ∀ y : Frames K d, |∑ i, F (col i y)| ≤ 1)
    (hf : ∀ z, -1 / (d : ℝ) ≤ F z) :
    ((d : ℝ) - 1) * (-1 / (d : ℝ)) ≤
      (∫ y, ∑ i, F (col i y) ∂β) - F (P (s K d)) := by
  let c : ℝ := -1 / (d : ℝ)
  let b := F (P (s K d))
  have hi : Integrable (fun y => ∑ i, F (col i y)) β :=
    Prices.integrable (Finset.measurable_sum _ fun i _ =>
      hm.comp (colMeasurable i)) hb β
  rw [le_sub_iff_add_le]
  calc
    _ = ∫ _ : Frames K d, ((d : ℝ) - 1) * c + b ∂β := by simp [b,c]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) hi
      filter_upwards [hflat] with y hy
      calc
        _ = ∑ i : Fin d, (c + if i = j then b-c else 0) := by
          rw [Finset.sum_add_distrib]
          simp
          <;> ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : i = j
          · simp [h,col,hy,b]
          · simpa [h,c] using hf (col i y)

private lemma price_arithmetic {a d z : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (ha1 : a < 1)
    (hz : (d-1) * (-1/d) ≤ z) :
    2 * (a^2 + (1-a^2)/d) ≤
      (a^2 + (1-a^2)/d)/d * (d * (2 - 1/d)) +
      (1-a^2)/d * z - 1/d * (d * (-1/d)) := by
  have hp : 0 ≤ (1-a^2)/d := div_nonneg (by nlinarith) hd.le
  have he : 2 * (a^2 + (1-a^2)/d) =
      (a^2 + (1-a^2)/d)/d * (d * (2 - 1/d)) +
      (1-a^2)/d * ((d-1)*(-1/d)) - 1/d * (d * (-1/d)) := by
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hz hp]

include hflat hd in
theorem lower {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    ((2*q d a : ℝ) : EReal) ≤ Prices.transport col (main β j a) (neg K d) := by
  obtain ⟨F,hm,hb,hf,hw,he,hmin⟩ := detector K hd ha ha1
  have hm' : Measurable F := by
    have eq : m = @RCLike.measurableSpace K _ :=
      bm.measurable_eq.trans (@BorelSpace.measurable_eq K _ RCLike.measurableSpace inferInstance).symm
    rw [eq]
    exact hm
  have hm := hm'
  have hv : ∀ y : Frames K d, |∑ i, F (col i y)| ≤ 1 := fun y => hf y.val y.property
  apply le_trans _ (Prices.borel_le col _ _ fun i => (colMeasurable i))
  refine le_trans ?_ (le_sSup ⟨F,hm,⟨3,hb⟩,hv,rfl⟩)
  apply EReal.coe_le_coe_iff.mpr
  rw [integral_main β j hflat hd ha ha1.le hm hb,integral_neg hm hb]
  simp only [hw,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact price_arithmetic (dim_pos hd) ha ha1 (tail_lower β j hflat hm hv hmin)

include hflat hd in
theorem lift_one : Prices.Lifts col (main β j 1) (neg K d) 0 := by
  letI : CompactSpace (Frames K d) := compact
  letI : Nonempty (Frames K d) := ⟨⟨e K d,basis_e K d⟩⟩
  apply Prices.existence col _ _ continuous_col le_rfl
  intro f
  have hb (x : Square K d) : |f x| ≤ ‖f‖ :=
    (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)
  change |(∫ x, f x ∂main β j 1) - ∫ x, f x ∂neg K d| ≤ _
  rw [integral_main β j hflat hd zero_le_one le_rfl f.continuous.measurable hb,
    integral_neg f.continuous.measurable hb]
  simp [q,w_one K hd]

include hflat hd in
theorem lift_zero : Prices.Lifts col (main β j 0) (neg K d) (2 / (d : ℝ)) := by
  letI : CompactSpace (Frames K d) := compact
  letI : Nonempty (Frames K d) := ⟨⟨e K d,basis_e K d⟩⟩
  have hp := dim_pos hd
  apply Prices.existence col _ _ continuous_col (by positivity)
  intro f
  have hb (x : Square K d) : |f x| ≤ ‖f‖ :=
    (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)
  change |(∫ x, f x ∂main β j 0) - ∫ x, f x ∂neg K d| ≤ _
  rw [integral_main β j hflat hd le_rfl zero_le_one f.continuous.measurable hb,
    integral_neg f.continuous.measurable hb]
  let g := Prices.columnSum col continuous_col f
  let y₀ : Frames K d := ⟨e K d,basis_e K d⟩
  have hi : |∫ y, g y ∂β| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := β)
      (f := fun y => g y) (Filter.Eventually.of_forall fun y => g.norm_coe_le_norm y)
  have he : |g y₀| ≤ ‖g‖ := (Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm y₀)
  simp only [w_zero K hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change |q d 0 / d * ((d : ℝ) * f (P (s K d))) +
    (1-(0:ℝ)^2)/d * ((∫ y, g y ∂β) - f (P (s K d))) - 1/d * g y₀| ≤ 2/d * ‖g‖
  have hq : q d 0 = 1 / (d : ℝ) := by simp [q]
  rw [hq]
  have hr (x u v : ℝ) :
      1/(d:ℝ)/d * (d*x) + (1-(0:ℝ)^2)/d * (u-x) - 1/d * v = (u-v)/d := by
    field_simp
    ring
  rw [hr,abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  exact (abs_sub _ _).trans (by linarith)

private theorem lift_upper {μ ν : Measure (Square K d)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : ℝ} (h : Prices.Lifts col μ ν B) :
    Prices.transport col μ ν ≤ (B : EReal) := by
  letI : CompactSpace (Frames K d) := compact
  letI : Nonempty (Frames K d) := ⟨⟨e K d,basis_e K d⟩⟩
  rw [(Prices.identification col μ ν continuous_col h).2.2]
  exact EReal.coe_le_coe_iff.mpr (Prices.cost_le _ _ _ h)

include hflat hd in
theorem at_one : Prices.transport col (main β j 1) (neg K d) = 0 := by
  refine le_antisymm (by simpa using lift_upper (lift_one β j hflat hd)) ?_
  apply le_trans _ (Prices.borel_le col _ _ colMeasurable)
  exact le_sSup ⟨fun _ => 0,measurable_const,⟨0,by simp⟩,
    by simp [Prices.values],by simp⟩

include hflat hd in
theorem at_zero :
    Prices.transport col (main β j 0) (neg K d) = ((2 / (d : ℝ) : ℝ) : EReal) := by
  apply le_antisymm (lift_upper (lift_zero β j hflat hd))
  simpa [q,mul_div_assoc'] using lower β j hflat hd le_rfl zero_lt_one

end ProjectiveMomentLifting.OrthoLaw
