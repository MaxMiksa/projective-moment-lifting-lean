import ProjectiveMomentLifting.CouplingNormalize

namespace ProjectiveMomentLifting.Coupling
open Quotient Finite

/-- The normalized finite equal-moment tests suffice for the original
Borel quotient. No positivity assumption on the proposed constant is needed. -/
theorem quotient {C : ℝ} (h : Tests C) : Cquot ℝ 3 ≤ C := by
  apply csSup_le ⟨_,witness_ratio ℝ (by decide : 3 ≤ 3)⟩
  rintro _ ⟨f,hf,hr,rfl⟩
  rw [div_le_iff₀ hr]
  have ne : (Radii f).Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty,Real.sInf_empty] at hr
    exact lt_irrefl _ hr
  have lower : BddBelow (Radii f) := by
    refine ⟨0,?_⟩
    rintro r ⟨m,hm⟩
    exact (abs_nonneg _).trans (hm _ (rotate_basis ℝ (by decide : (0 : Fin 3) ≠ 1)))
  have err : BddBelow (Errors f) := by
    refine ⟨0,?_⟩
    rintro r ⟨A,_,ha⟩
    exact (abs_nonneg _).trans (ha _ (plane_unit (by decide : (0 : Fin 3) ≠ 1)
      (x := 1) (y := 0) (by norm_num)))
  have le (r) (mem : r ∈ Radii f) : sInf (Errors f) ≤ C*r :=
    csInf_le err (fit h hf (hr.trans_le (csInf_le lower mem)) mem)
  rcases h.nonneg.eq_or_lt with e|p
  · obtain ⟨r,mem⟩ := ne
    simpa [← e] using le r mem
  rw [mul_comm,← div_le_iff₀ p]
  exact le_csInf ne (fun r mem => (div_le_iff₀ p).mpr (by rw [mul_comm];exact le r mem))

end ProjectiveMomentLifting.Coupling
