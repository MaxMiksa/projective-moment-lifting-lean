import ProjectiveMomentLifting.OrthoFitReal
import ProjectiveMomentLifting.ComplexSeeds

/-! Quotient and trace-controlled pointwise estimates for both scalar fields. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoFit
open Quotient Finite

theorem complex_general {d : ℕ} (hd : 4 ≤ d) : Fits ℂ d (25/9) (59/18) := by
  have ha := DimensionBounds.all_blocks ComplexSeeds.ordinary ComplexSeeds.endpoints hd
  exact assemble (by norm_num) (by norm_num) (by norm_num)
    (fun _ hf _ hr => Intervals.complex_fit hd ha hf hr) (complex_pointwise hd ha)

end ProjectiveMomentLifting.OrthoFit
