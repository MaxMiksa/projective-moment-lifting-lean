import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import ProjectiveMomentLifting.Budget
open scoped InnerProductSpace ComplexConjugate
open Module Submodule
namespace ProjectiveMomentLifting.Axis
noncomputable section
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {F : E → ℝ} {H W : Submodule 𝕜 E} {δ : ℝ}

theorem pad (hH : 3 ≤ finrank 𝕜 H) (V : Submodule 𝕜 E)
    (hv : V ≤ H) (hd : finrank 𝕜 V ≤ 3) :
    ∃ U : Submodule 𝕜 E, U ≤ H ∧ finrank 𝕜 U = 3 ∧ V ≤ U := by
  by_cases h : finrank 𝕜 V = 3
  · exact ⟨V, hv, h, le_rfl⟩
  have hn : ¬ H ≤ V := fun hh => h (le_antisymm hd (hH.trans (finrank_mono hh)))
  change ¬ ∀ ⦃x : E⦄, x ∈ H → x ∈ V at hn
  push_neg at hn
  obtain ⟨x,hx,hxv⟩ := hn
  have h0 : x ≠ 0 := by rintro rfl; exact hxv (zero_mem _)
  have hlt : V < V ⊔ span 𝕜 {x} :=
    by
      refine lt_of_le_of_ne le_sup_left (fun eq => hxv ?_)
      rw [eq]
      exact mem_sup_right (mem_span_singleton_self x)
  have hs := finrank_lt_finrank_of_lt hlt
  have ha := finrank_sup_add_finrank_inf_eq V (span 𝕜 {x})
  rw [finrank_span_singleton h0] at ha
  obtain ⟨U,hu,hu3,hvu⟩ := pad hH (V ⊔ span 𝕜 {x}) (sup_le hv ((span_singleton_le_iff_mem x H).mpr hx))
    (by omega)
  exact ⟨U,hu,hu3,le_trans le_sup_left hvu⟩
termination_by 3 - finrank 𝕜 V
decreasing_by omega

theorem triple (hH : 3 ≤ finrank 𝕜 H) {e y z : E}
    (he : e ∈ H) (hy : y ∈ H) (hz : z ∈ H) :
    ∃ V : Submodule 𝕜 E, V ≤ H ∧ finrank 𝕜 V = 3 ∧ e ∈ V ∧ y ∈ V ∧ z ∈ V := by
  have h1 (x : E) : finrank 𝕜 (span 𝕜 {x}) ≤ 1 := by
    by_cases hx : x = 0
    · rw [hx, span_zero_singleton]; simp
    · exact (finrank_span_singleton hx).le
  let U := span 𝕜 {e} ⊔ span 𝕜 {y}
  have h2 : finrank 𝕜 U ≤ 2 := by
    unfold U
    have := finrank_sup_add_finrank_inf_eq (span 𝕜 {e}) (span 𝕜 {y})
    have := h1 e
    have := h1 y
    omega
  have h3 : finrank 𝕜 ↥(U ⊔ span 𝕜 {z}) ≤ 3 := by
    have := finrank_sup_add_finrank_inf_eq U (span 𝕜 {z})
    have := h1 z
    omega
  obtain ⟨V,hvH,hv3,hsV⟩ := pad hH _ (sup_le (sup_le
    ((span_singleton_le_iff_mem e H).mpr he) ((span_singleton_le_iff_mem y H).mpr hy))
    ((span_singleton_le_iff_mem z H).mpr hz)) h3
  exact ⟨V,hvH,hv3,hsV (mem_sup_left (mem_sup_left (mem_span_singleton_self e))),
    hsV (mem_sup_left (mem_sup_right (mem_span_singleton_self y))),
    hsV (mem_sup_right (mem_span_singleton_self z))⟩

omit [FiniteDimensional 𝕜 E] in
theorem pyth {e y : E} (he : ‖e‖ = 1) (hy : ⟪e,y⟫_𝕜 = 0) (a : 𝕜) :
    ‖a • e + y‖ ^ 2 = ‖a‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • e) y
    (by rw [inner_smul_left, hy, mul_zero] : ⟪a • e,y⟫_𝕜 = 0)
  simpa [pow_two, norm_smul, he] using h

theorem unit (h : 0 < finrank 𝕜 W) : ∃ e ∈ W, ‖e‖ = 1 := by
  haveI : Nontrivial W := finrank_pos_iff.mp h
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  let w := (‖v‖ : 𝕜)⁻¹ • v
  exact ⟨w,w.property,show ‖w‖ = 1 from norm_smul_inv_norm (𝕜 := 𝕜) hv⟩

end
end ProjectiveMomentLifting.Axis
