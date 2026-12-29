import ProjectiveMomentLifting.OrthoTests
import ProjectiveMomentLifting.OrthoLower

/-! Sharp mass lower test, two simultaneous upper bounds and the recoil.
The parameter a equals one minus the displacement. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoLaw
open MeasureTheory OrthoRows OrthoFit Quotient
open scoped BoundedContinuousFunction
variable {K : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K] {d : ℕ} {a U V : ℝ}
local instance : BorelSpace (Frames K d) :=
  inferInstanceAs (BorelSpace (↥{U : Square K d | Quotient.Basis U}))
local instance : CompactSpace (Frames K d) := compact
local instance : Nonempty (Frames K d) := ⟨⟨_,basis_e K d⟩⟩

variable (β : Measure (Frames K d)) [IsProbabilityMeasure β] (j : Fin d)

/-- The parameter a may be zero, so the pure flat endpoint is included. -/
def Bounds (a U V : ℝ) : Prop :=
    ((2*q d a : ℝ) : EReal) ≤ Prices.transport col (main β j a) (neg K d) ∧
    Prices.transport col (main β j a) (neg K d) ≤
      ((min ((30+16*Real.sqrt 2)*q d a) (V+2/d) : ℝ) : EReal) ∧
    Prices.transport col (rem β j a) (opp K d a) ≤
      ((min ((32+16*Real.sqrt 2)*q d a) (2*U) : ℝ) : EReal)

theorem lifts (hflat : ∀ᵐ y ∂β, y.val j = s K d)
    (hd : 3 ≤ d) (ha : 0 ≤ a) (ha1 : a ≤ 1) (fit : Fits K d U V) :
    Prices.Lifts col (main β j a) (neg K d) (min ((2*U+2)*q d a) (V+2/d)) ∧
    Prices.Lifts col (rem β j a) (opp K d a) (min ((4*U+2)*q d a) (2*U)) := by
  have hq := q_pos hd a
  have hu := fit.1
  have hv := fit.2.2.1
  have hb (F : Square K d →ᵇ ℝ) (M : Square K d) (h : Quotient.Basis M) :
      |total (F ∘ P) M| ≤ ‖Prices.columnSum col continuous_col F‖ :=
    (Real.norm_eq_abs _).symm.trans_le
      ((Prices.columnSum col continuous_col F).norm_coe_le_norm ⟨M,h⟩)
  constructor
  · apply Prices.existence _ _ _ continuous_col (le_min (by positivity) (by positivity))
    exact fun F => (tested β j hflat hd ha ha1 fit F (norm_nonneg _) (hb F)).1
  · apply Prices.existence _ _ _ continuous_col (le_min (by positivity) (by positivity))
    exact fun F => (tested β j hflat hd ha ha1 fit F (norm_nonneg _) (hb F)).2

theorem bounds (hflat : ∀ᵐ y ∂β, y.val j = s K d)
    (hd : 3 ≤ d) (ha : 0 ≤ a) (ha1 : a < 1) (fit : Fits K d U V) :
    Bounds β j a U V := by
  obtain ⟨hm,hr⟩ := lifts β j hflat hd ha ha1.le fit
  refine ⟨lower β j hflat hd ha ha1,?_,?_⟩
  · rw [(Prices.identification _ _ _ continuous_col hm).2.2,EReal.coe_le_coe_iff]
    exact (Prices.cost_le _ _ _ hm).trans (min_le_min
      (mul_le_mul_of_nonneg_right (by linarith [fit.2.1,Real.sqrt_nonneg 2]) (q_pos hd a).le) le_rfl)
  · rw [(Prices.identification _ _ _ continuous_col hr).2.2,EReal.coe_le_coe_iff]
    exact (Prices.cost_le _ _ _ hr).trans (min_le_min
      (mul_le_mul_of_nonneg_right (by linarith [fit.2.1,Real.sqrt_nonneg 2]) (q_pos hd a).le) le_rfl)

section
theorem real_three (μ : Measure (Frames ℝ 3))
    [IsProbabilityMeasure μ] (i : Fin 3) (hf : ∀ᵐ y ∂μ, y.val i = s ℝ 3)
    (ha : 0 ≤ a) (ha1 : a < 1) : Bounds μ i a Discount.u 4 :=
  bounds μ i hf (by decide) ha ha1 OrthoFit.real_three

theorem real_general (hd : 4 ≤ d) (μ : Measure (Frames ℝ d))
    [IsProbabilityMeasure μ] (i : Fin d) (hf : ∀ᵐ y ∂μ, y.val i = s ℝ d)
    (ha : 0 ≤ a) (ha1 : a < 1) : Bounds μ i a (5/2) 3 :=
  bounds μ i hf (by omega) ha ha1 (OrthoFit.real_general hd)

theorem real_improved (hd : d = 6 ∨ 8 ≤ d) (μ : Measure (Frames ℝ d))
    [IsProbabilityMeasure μ] (i : Fin d) (hf : ∀ᵐ y ∂μ, y.val i = s ℝ d)
    (ha : 0 ≤ a) (ha1 : a < 1) : Bounds μ i a (123/50) 3 :=
  bounds μ i hf (by omega) ha ha1 (OrthoFit.real_improved hd)

theorem complex_three (μ : Measure (Frames ℂ 3))
    [IsProbabilityMeasure μ] (i : Fin 3) (hf : ∀ᵐ y ∂μ, y.val i = s ℂ 3)
    (ha : 0 ≤ a) (ha1 : a < 1) : Bounds μ i a 3 4 :=
  bounds μ i hf (by decide) ha ha1 OrthoFit.complex_three

theorem complex_general (hd : 4 ≤ d) (μ : Measure (Frames ℂ d))
    [IsProbabilityMeasure μ] (i : Fin d) (hf : ∀ᵐ y ∂μ, y.val i = s ℂ d)
    (ha : 0 ≤ a) (ha1 : a < 1) : Bounds μ i a (25/9) (59/18) :=
  bounds μ i hf (by omega) ha ha1 (OrthoFit.complex_general hd)

end
end ProjectiveMomentLifting.OrthoLaw
