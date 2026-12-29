import ProjectiveMomentLifting.SignalCubic
import ProjectiveMomentLifting.SignalBounds

noncomputable section
namespace ProjectiveMomentLifting.Signal
open MeasureTheory Set
set_option maxHeartbeats 1200000

theorem complex_absolute :
    (∫ t, |Beta.K 4 1 t| ∂complexLaw) = 387/125 := by
  have e : Beta.K 4 1 = fun t => 20*t-4 := by
    funext t
    unfold Beta.K
    ring
  rw [e,abs_formula complex_support _ _ (1/5) (by norm_num) (by norm_num),
    complex_mean,complex_G (by norm_num) (by norm_num),complex_F (by norm_num) (by norm_num)]
  norm_num

theorem complex_four :
    ∃ ψ : ℝ → ℝ, Shape 4 ψ ∧
      0 ≤ (∫ t, ψ t ∂Beta.base 4 1) ∧ (∫ t, ψ t ∂Beta.base 4 1) ≤ 1/2 ∧
      0.048*1.5*(1+(∫ t, |Beta.K 4 1 t| ∂Beta.base 4 1)) <
        (∫ t, (-Beta.K 4 1 t-2)*ψ t ∂Beta.base 4 1) ∧
      4 ≤ 1.5*(1+(∫ t, |Beta.K 4 1 t| ∂Beta.base 4 1)) := by
  have h : (0.1:ℝ) < 0.10001 := by norm_num
  refine ⟨wave 0.1 0.10001,shape _ (by norm_num) h (by norm_num),?_⟩
  obtain ⟨lo,hi,_,mg⟩ := compare complex_support h
  rw [complex_F (by norm_num) (by norm_num),complex_F (by norm_num) (by norm_num)] at lo hi
  rw [complex_G (by norm_num) (by norm_num),complex_G (by norm_num) (by norm_num),
    complex_mean] at mg
  have e (t : ℝ) : -Beta.K 4 1 t-2 = (-20)*t+2 := by
    unfold Beta.K
    ring
  change 0 ≤ mean complexLaw (wave 0.1 0.10001) ∧ mean complexLaw (wave 0.1 0.10001) ≤ 1/2 ∧
    0.048*1.5*(1+(∫ t, |Beta.K 4 1 t| ∂complexLaw)) <
    (∫ t, (-Beta.K 4 1 t-2)*wave 0.1 0.10001 t ∂complexLaw) ∧
    4 ≤ 1.5*(1+(∫ t, |Beta.K 4 1 t| ∂complexLaw))
  rw [complex_absolute]
  refine ⟨by linarith,by linarith,?_,by norm_num⟩
  simp_rw [e]
  rw [affine_formula complex_support h]
  linarith

end ProjectiveMomentLifting.Signal
