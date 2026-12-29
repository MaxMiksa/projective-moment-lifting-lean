import ProjectiveMomentLifting.MovingTests
import ProjectiveMomentLifting.SignalResults

/-! Numerical witnesses for the two moving tests. -/

noncomputable section
namespace ProjectiveMomentLifting.Moving
open MeasureTheory Radial

set_option maxHeartbeats 1200000

private theorem continuous_base {d a : ℝ} (hd : 1 < d) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (Beta.base d a) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) hf.continuousOn
  apply Beta.bounded_integrable ha (mul_pos (sub_pos.mpr hd) ha) hf.measurable (C := C)
  intro t ht
  exact (Real.norm_eq_abs _).symm.trans_le (hC t ⟨ht.1.le,ht.2.le⟩)

private theorem kernel_eq (d n : ℕ) : K d n = Beta.K d (1/(n:ℝ)) := by
  funext t
  unfold K Beta.K
  ring

theorem real_numbers : ∃ (ψ : ℝ → ℝ) (a r : ℝ),
    let μ := Beta.base 3 (1/(2:ℝ))
    let u := ∫ t, ψ t ∂μ
    let T := 1+(∫ t, |K 3 2 t| ∂μ)
    let m := ∫ t, K 3 2 t * ψ t ∂μ
    Params 3 ψ u a T r ∧ 3.048*T < T*threshold 3 + r + a*(-1-m) := by
  obtain ⟨ψ,h,lo,hi,gap⟩ := Signal.real_three
  refine ⟨ψ,-1,-1*(1-3*(∫ t, ψ t ∂Beta.base 3 (1/2))),?_⟩
  dsimp only
  rw [kernel_eq]
  push_cast
  have i : Integrable ψ (Beta.base 3 (1/2)) :=
    continuous_base (by norm_num) (by norm_num) h.continuous
  have j : Integrable (fun t => Beta.K 3 (1/2) t * ψ t) (Beta.base 3 (1/2)) :=
    continuous_base (by norm_num) (by norm_num)
      ((show Continuous (Beta.K 3 (1/2)) by unfold Beta.K; fun_prop).mul h.continuous)
  simp_rw [add_mul] at gap
  rw [integral_add j (i.const_mul 3),integral_const_mul] at gap
  refine ⟨⟨h,lo,hi,?_,Or.inl ⟨rfl,rfl,rfl⟩⟩,?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => abs_nonneg _)
  · norm_num [threshold]
    linarith

theorem complex_numbers : ∃ (ψ : ℝ → ℝ) (a r : ℝ),
    let μ := Beta.base 4 (1/(1:ℝ))
    let u := ∫ t, ψ t ∂μ
    let T := 1+(∫ t, |K 4 1 t| ∂μ)
    let m := ∫ t, K 4 1 t * ψ t ∂μ
    Params 4 ψ u a T r ∧ 2.548*T < T*threshold 4 + r + a*(-1-m) := by
  obtain ⟨ψ,h,lo,hi,gap,hT⟩ := Signal.complex_four
  refine ⟨ψ,2/3,2/3*(1-2*(∫ t, ψ t ∂Beta.base 4 1)),?_⟩
  dsimp only
  rw [kernel_eq]
  norm_num only [Nat.cast_one,Nat.cast_ofNat,div_one]
  have i : Integrable ψ (Beta.base 4 1) :=
    continuous_base (by norm_num) (by norm_num) h.continuous
  have j : Integrable (fun t => Beta.K 4 1 t * ψ t) (Beta.base 4 1) :=
    continuous_base (by norm_num) (by norm_num)
      ((show Continuous (Beta.K 4 1) by unfold Beta.K; fun_prop).mul h.continuous)
  simp_rw [sub_mul,neg_mul] at gap
  have j' : Integrable (fun t => -(Beta.K 4 1 t * ψ t)) (Beta.base 4 1) := j.neg
  rw [integral_sub j' (i.const_mul 2),integral_neg,integral_const_mul] at gap
  refine ⟨⟨h,lo,hi,by linarith,Or.inr ⟨rfl,rfl,rfl,hT⟩⟩,?_⟩
  norm_num [threshold]
  linarith

end ProjectiveMomentLifting.Moving
