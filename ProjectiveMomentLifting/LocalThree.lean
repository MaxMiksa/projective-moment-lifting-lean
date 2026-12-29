import ProjectiveMomentLifting.LocalThreeCore
import ProjectiveMomentLifting.Reflection

/-! Local operator estimates over the two scalar fields. -/
noncomputable section
namespace ProjectiveMomentLifting.LocalThree

open scoped InnerProductSpace ComplexConjugate
open Quotient OrbitLaw

variable {M : ℝ}

theorem realFit : CoordinateFit ℝ := by
  intro f r hf hr
  exact Reflection.fit hf hr

theorem complexFit : CoordinateFit ℂ := by
  intro f r hf hr
  let p : Grouped.Plan := ⟨3, 1, Or.inr ⟨rfl, le_rfl⟩⟩
  obtain ⟨F⟩ := complex_grouping p rfl f hf
  obtain ⟨A,hA,he⟩ := Finite.grouped_fit F hr
  refine ⟨A,hA,fun x hx => ?_⟩
  have h := he x hx
  have hr' : 0 ≤ r := by
    by_contra! hn
    exact (not_lt_of_ge (le_trans (abs_nonneg _) h))
      (mul_neg_of_pos_of_neg (by linarith [p.bounds.1]) hn)
  exact h.trans (mul_le_mul_of_nonneg_right p.bounds.2.1 hr')

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {F : E → ℝ}

theorem fit_real (hd : Module.finrank ℝ V = 3) [FiniteDimensional ℝ V]
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : ℝ) (x : E), F (a • x) = ‖a‖ ^ 2 * F x)
    (hw : ∀ b c : OrthonormalBasis (Fin 3) ℝ V,
      (∑ i, F (b i : E)) - (∑ i, F (c i : E)) ≤ M) :
    ∃ T : E →L[ℝ] E, ∀ x ∈ V, |F x - RCLike.re ⟪x,T x⟫_ℝ| ≤ 2 * M * ‖x‖ ^ 2 :=
  fit realFit hd hm hb hs hw

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {V : Submodule ℂ E} {F : E → ℝ}

theorem fit_complex (hd : Module.finrank ℂ V = 3) [FiniteDimensional ℂ V]
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : ℂ) (x : E), F (a • x) = ‖a‖ ^ 2 * F x)
    (hw : ∀ b c : OrthonormalBasis (Fin 3) ℂ V,
      (∑ i, F (b i : E)) - (∑ i, F (c i : E)) ≤ M) :
    ∃ T : E →L[ℂ] E, ∀ x ∈ V, |F x - RCLike.re ⟪x,T x⟫_ℂ| ≤ 2 * M * ‖x‖ ^ 2 :=
  fit complexFit hd hm hb hs hw

end

end ProjectiveMomentLifting.LocalThree
