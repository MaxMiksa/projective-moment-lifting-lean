import ProjectiveMomentLifting.AxisPolyCore

noncomputable section
namespace ProjectiveMomentLifting.AxisPoly
open Cyclic MeasureTheory Set
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

/-! Two adjacent derivative identities yield a primitive that
vanishes at both endpoints for every positive even degree. -/

theorem derivatives (n : ℕ) (x : ℝ) :
    ∃ u v : ℝ, HasDerivAt (L n) u x ∧ HasDerivAt (L (n+1)) v x ∧
      v = x*u + ((n:ℝ)+1)*L n x ∧ x*v-u = ((n:ℝ)+1)*L (n+1) x := by
  induction n with
  | zero =>
    refine ⟨0,1,?_,?_,?_,?_⟩
    · simpa only [show L 0 = (fun _ => 1) from funext L_zero] using
        (hasDerivAt_const x (1:ℝ))
    · rw [show L (0+1) = (fun t => t) from funext L_one]
      exact hasDerivAt_id' x
    · simp
    · simp
  | succ n ih =>
    obtain ⟨u,v,hu,hv,e,f⟩ := ih
    refine ⟨v,x*v+((n:ℝ)+2)*L (n+1) x,hv,?_,?_,?_⟩
    · have h : L (n+2) = fun t =>
          ((2*(n:ℝ)+3)*t*L (n+1) t - ((n:ℝ)+1)*L n t)/((n:ℝ)+2) := by
        funext t
        rw [eq_div_iff (by positivity),mul_comm,step]
      rw [h]
      have der := ((((hasDerivAt_id' x).const_mul (2*(n:ℝ)+3)).mul hv).sub
        (hu.const_mul ((n:ℝ)+1))).div_const ((n:ℝ)+2)
      convert der using 1
      rw [eq_div_iff (by positivity)]
      linear_combination -( (n:ℝ)+1)*f
    · push_cast
      ring
    · push_cast
      linear_combination x*f - e - step n x

theorem primitive (n : ℕ) (x : ℝ) :
    HasDerivAt (fun r => r*L (n+1) r-L n r) (((n:ℝ)+2)*L (n+1) x) x := by
  obtain ⟨u,v,hu,hv,_,e⟩ := derivatives n x
  convert ((hasDerivAt_id' x).mul hv).sub hu using 1
  linarith

theorem even_mean {m : ℕ} (h : m%2 = 0) (hp : 0 < m) :
    (∫ x in (0:ℝ)..1, L m x) = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => primitive n x)
    ((continuous_const.mul (continuous_L (n+1))).intervalIntegrable _ _)
  have z : L n 0 = 0 := by simp [L,show n%2 ≠ 0 by omega]
  rw [intervalIntegral.integral_const_mul,L_at_one,L_at_one,z] at e
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
  linarith

end ProjectiveMomentLifting.AxisPoly
