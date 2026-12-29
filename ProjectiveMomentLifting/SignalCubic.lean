import ProjectiveMomentLifting.SignalCuts

noncomputable section
namespace ProjectiveMomentLifting.Signal
open MeasureTheory Set
set_option maxHeartbeats 1200000

/-! Polynomial antiderivatives for the complex four dimensional law. -/

def complexLaw := Beta.base 4 1
theorem complex_eq : complexLaw = Beta.law 1 3 := by norm_num [complexLaw,Beta.base]

instance : IsProbabilityMeasure complexLaw := by
  rw [complex_eq]
  exact Beta.probability zero_lt_one (by norm_num)

theorem complex_support : Supported complexLaw := by
  rw [complex_eq]
  exact Beta.support _ _

theorem complex_mean : (∫ t, t ∂complexLaw) = 1/4 :=
  Beta.mean_T (by norm_num) (by norm_num)

theorem polynomial (t : ℝ) : Beta.weight 1 3 t = (1-t)^2 := by
  rw [Beta.weight,sub_self,Real.rpow_zero,one_mul,show (3:ℝ)-1 = ((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

theorem complex_mass {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioo (0:ℝ) x, Beta.weight 1 3 t) = x-x^2+x^3/3 := by
  have der (t : ℝ) : HasDerivAt (fun u => u-u^2+u^3/3) ((1-t)^2) t := by
    have h := hasDerivAt_id' t
    convert (h.sub (h.pow 2)).add ((h.pow 3).div_const 3) using 1
    norm_num
    ring
  simp_rw [polynomial]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem complex_z : Beta.Z 1 3 = 1/3 := by
  rw [Beta.Z,complex_mass zero_le_one]
  norm_num

theorem complex_F {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    F complexLaw x = 3*x-3*x^2+x^3 := by
  rw [complex_eq,F_eq zero_lt_one (by norm_num) hu,complex_z,complex_mass hx]
  ring

theorem complex_G {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    G complexLaw x = 3*x^2/2-2*x^3+3*x^4/4 := by
  have der (t : ℝ) :
      HasDerivAt (fun u => u^2/2-2*u^3/3+u^4/4) ((1-t)^2*t) t := by
    have h := hasDerivAt_id' t
    convert (((h.pow 2).div_const 2).sub (((h.pow 3).const_mul 2).div_const 3)).add
      ((h.pow 4).div_const 4) using 1
    norm_num
    ring
  unfold G
  rw [complex_eq,trunc zero_lt_one (by norm_num) hu (fun t => t),complex_z]
  simp_rw [polynomial]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

end ProjectiveMomentLifting.Signal
