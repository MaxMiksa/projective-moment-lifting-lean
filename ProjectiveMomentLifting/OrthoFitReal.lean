import ProjectiveMomentLifting.Discount
import ProjectiveMomentLifting.OrthoFitThree
import ProjectiveMomentLifting.RealSeeds

noncomputable section
namespace ProjectiveMomentLifting.OrthoFit
open Quotient Finite

theorem real_three : Fits ℝ 3 Discount.u 4 :=
  assemble Discount.u_pos.le (by linarith [Discount.u_lt]) (by norm_num)
    Discount.fit real_pointwise_three

theorem real_general {d : ℕ} (hd : 4 ≤ d) : Fits ℝ d (5/2) 3 :=
  assemble (by norm_num) (by norm_num) (by norm_num)
    (fun _ hf _ hr => Intervals.real_fit hd hf hr) (real_pointwise hd)

theorem real_improved {d : ℕ} (hd : d = 6 ∨ 8 ≤ d) : Fits ℝ d (123/50) 3 :=
  assemble (by norm_num) (by norm_num) (by norm_num)
    (fun _ hf _ hr => NewBlocks.real_fit (by omega) (NewBlocks.all_blocks RealSeeds.seeds hd) hf hr)
    (real_pointwise (by omega))

end ProjectiveMomentLifting.OrthoFit
