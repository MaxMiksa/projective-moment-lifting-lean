import ProjectiveMomentLifting.ExpansionApproximation
import ProjectiveMomentLifting.ExpansionTail

/-! Mean-square convergence and the exact energy above the finite cutoff. -/

noncomputable section
namespace ProjectiveMomentLifting.Expansion
open Filter Topology Cyclic

theorem parseval {P : ℕ → ℝ → ℝ} (h : Family P) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 2 N, (coeff P k)^2/(4*(k:ℝ)+1))
      atTop (𝓝 (∫ r in (0:ℝ)..1, density r ^ 2)) := by
  have e : Tendsto (fun N : ℕ => ∫ r in (0:ℝ)..1,
      (error P (Finset.Icc 2 N) r)^2) atTop (𝓝 0) := converge h
  have u := (tendsto_const_nhds (x := ∫ r in (0:ℝ)..1, density r ^ 2)
    (f := (atTop : Filter ℕ))).sub e
  simpa only [finite_identity h,sub_sub_cancel,sub_zero] using u

end ProjectiveMomentLifting.Expansion
