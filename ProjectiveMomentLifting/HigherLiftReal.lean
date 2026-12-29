import ProjectiveMomentLifting.HigherLiftAngular

noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Finset

theorem even_sum (f : ℕ → ℝ) (i : ℕ) (h : ∀ k < i, f (2*k+1) = 0) :
    ∑ j ∈ range (2*i+1), f j = ∑ k ∈ range (i+1), f (2*k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega,sum_range_succ,sum_range_succ,
      h i (by omega),add_zero,ih (fun k hk => h k (by omega)),sum_range_succ (n := i+1)]
    rw [show 2*i+1+1=2*(i+1) by omega]

theorem real_symmetry (A z : ℝ) (i : ℕ) :
    (‖A+z‖^2)^i + (‖A+ -z‖^2)^i =
    ∑ k ∈ range (i+1), 2 * ((2*i).choose (2*k):ℝ) * (‖A‖^2)^k * (‖z‖^2)^(i-k) := by
  simp only [Real.norm_eq_abs,sq_abs,← pow_mul]
  rw [add_pow,add_pow,← sum_add_distrib,even_sum _ i]
  · apply sum_congr rfl
    intro k hk
    rw [show 2*i-2*k = 2*(i-k) by omega, pow_mul (-z),neg_sq,← pow_mul]
    ring
  · intro k hk
    rw [show 2*i-(2*k+1) = 2*(i-k-1)+1 by omega,pow_succ (-z),pow_mul (-z),neg_sq,← pow_mul,
      pow_succ z]
    ring

theorem real_circular (p : Plan) (hn : p.n = 2) : Circular ℝ p := by
  intro Ω _ _ _ _ ν _ A Z hZ h i _ _
  have he := h (-1) (by simp) (fun z => (‖A+z‖^2)^i)
  simp only [neg_one_mul] at he
  have hi : Integrable (fun x => (‖A + Z x‖^2)^i) ν :=
    (((continuous_const.add hZ).norm.pow 2).pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => (‖A + -Z x‖^2)^i) ν :=
    (((continuous_const.add hZ.neg).norm.pow 2).pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hk (k : ℕ) (_ : k ∈ range (i+1)) : Integrable (fun x =>
      2 * ((2*i).choose (2*k):ℝ) * (‖A‖^2)^k * (‖Z x‖^2)^(i-k)) ν :=
    (((hZ.norm.pow 2).pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  have hh := integral_add hi hj
  simp_rw [real_symmetry,he] at hh
  rw [← hh,integral_finset_sum _ hk,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul,multiplicity,if_pos hn]
  ring

end ProjectiveMomentLifting.HigherLift
