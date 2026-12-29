import ProjectiveMomentLifting.SignalRadial
import ProjectiveMomentLifting.SignalBounds

noncomputable section
namespace ProjectiveMomentLifting.Signal
open MeasureTheory Set
set_option maxHeartbeats 1200000

/-! The transition interval has width one hundred thousandth.
Only rational lower and upper bounds on square roots are needed. -/

theorem real_absolute :
    (∫ t, |Beta.K 3 (1/2) t| ∂realLaw) = 1 + 2*Real.sqrt (1/5) := by
  have e : Beta.K 3 (1/2) = fun t => (15/2)*t-3/2 := by
    funext t
    unfold Beta.K
    ring
  rw [e,abs_formula real_support _ _ (1/5) (by norm_num) (by norm_num),
    real_mean,real_G (by norm_num) (by norm_num),real_F (by norm_num) (by norm_num)]
  ring

theorem real_three :
    ∃ ψ : ℝ → ℝ, Shape 3 ψ ∧
      0 ≤ (∫ t, ψ t ∂Beta.base 3 (1/2)) ∧ (∫ t, ψ t ∂Beta.base 3 (1/2)) ≤ 1/2 ∧
      0.048*(1+(∫ t, |Beta.K 3 (1/2) t| ∂Beta.base 3 (1/2))) <
        (∫ t, (Beta.K 3 (1/2) t+3)*ψ t ∂Beta.base 3 (1/2)) := by
  have h : (0.04:ℝ) < 0.04001 := by norm_num
  refine ⟨wave 0.04 0.04001,shape _ (by norm_num) h (by norm_num),?_⟩
  have u := compare real_support h
  obtain ⟨lo,hi,mg,_⟩ := u
  rw [real_F (by norm_num) (by norm_num),real_F (by norm_num) (by norm_num)] at lo hi
  rw [real_G (by norm_num) (by norm_num),real_G (by norm_num) (by norm_num),real_mean] at mg
  have s : Real.sqrt 0.04 = 0.2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have r : 0.9797 ≤ Real.sqrt (1-0.04001) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1-0.04001 by norm_num),
      Real.sqrt_nonneg (1-0.04001)]
  have k : Real.sqrt (1/5) ≤ 0.448 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/5 by norm_num)]
  have y : Real.sqrt 0.04001 ≤ 0.3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 0.04001 by norm_num)]
  have z : Real.sqrt (1-0.04) ≤ 1 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1-0.04 by norm_num)]
  have e : (fun t => Beta.K 3 (1/2) t+3) = fun t => 15/2*t+3/2 := by
    funext t
    unfold Beta.K
    ring
  change 0 ≤ mean realLaw (wave 0.04 0.04001) ∧ mean realLaw (wave 0.04 0.04001) ≤ 1/2 ∧
    0.048*(1+(∫ t, |Beta.K 3 (1/2) t| ∂realLaw)) <
    (∫ t, (Beta.K 3 (1/2) t+3)*wave 0.04 0.04001 t ∂realLaw)
  refine ⟨by linarith,by linarith,?_⟩
  rw [real_absolute]
  simp_rw [show ∀ t, Beta.K 3 (1/2) t+3 = 15/2*t+3/2 from congrFun e]
  rw [affine_formula real_support h]
  linarith

end ProjectiveMomentLifting.Signal
