import ProjectiveMomentLifting.PlaneMomentsBeta
import ProjectiveMomentLifting.PlaneMomentsFourth

/-! Radial comparison for an arc on the unit sphere. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open HighOrder HigherLift MeasureTheory
set_option maxHeartbeats 1200000

theorem radialProduct {D : ℝ} (hD : 0 < D) (m n : ℕ) :
    radial D m * radial D n ≤ radial D (m+n) := by
  induction n with
  | zero => simp [radial]
  | succ n ih =>
    rw [radial, ← mul_assoc,Nat.add_succ,radial]
    apply mul_le_mul ih _ (by positivity) (radial_pos hD _).le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]

theorem radialControl {D b : ℝ} (hD : 0 < D) (hb : 0 < b)
    {i : ℕ} (hi : 2 ≤ i) (hd : D + 4*i ≤ 2*b) :
    radial D i ^ 4 ≤ 4 * radial b 2 * radial D (4*i-2) := by
  have h : radial D i ^ 4 ≤ radial D (4*i) := by
    rw [show 4*i = i+i+(i+i) by omega, show 4 = 2*2 by decide, pow_mul]
    have q := radialProduct hD i i
    rw [← sq] at q
    exact (pow_le_pow_left₀ (sq_nonneg _) q 2).trans
      (by rw [sq];exact radialProduct hD (i+i) (i+i))
  refine h.trans ?_
  let k := 4*i-2
  have hk : (k:ℝ)+1 ≤ 4*i := by exact_mod_cast (show k+1 ≤ 4*i by unfold k;omega)
  conv_lhs => rw [show 4*i = k+1+1 by unfold k;omega,radial,radial,mul_assoc]
  rw [mul_comm (4 * _)]
  apply mul_le_mul_of_nonneg_left _ (radial_pos hD k).le
  calc
    _ ≤ 4*b*(4*b) := mul_le_mul (by linarith) (by push_cast;linarith) (by positivity) (by positivity)
    _ ≤ _ := by norm_num [radial];linarith

theorem angularRatio {a : ℝ} (ha : 1/2 ≤ a) (hu : a ≤ 1)
    {i : ℕ} (hi : 2 ≤ i) :
    (Real.pi/2*(2*i))^4 * radial a 2 * 4 * radial a (4*i-2) ≤
      (5*(i:ℝ)*8^i)^4 * radial a i ^ 4 := by
  have hpa : 0 < a := by linarith
  have hv : radial a 2 ≤ 8 := by norm_num [radial];nlinarith
  have ht : 12 * radial a (4*i-2) ≤ radial a (4*i-1) := by
    rw [show 4*i-1 = 4*i-2+1 by omega,radial,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (radial_pos hpa _).le
    linarith [show (6:ℝ) ≤ ((4*i-2:ℕ):ℝ) by exact_mod_cast (show 6 ≤ 4*i-2 by omega)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi/2 * (2*i))
    (show Real.pi/2 * (2*i) ≤ 4*(i:ℝ) by nlinarith [Real.pi_le_four,Nat.cast_nonneg (α:=ℝ) i]) 4
  have h := radial_ratio ha hu (show 1 ≤ i by omega)
  have hr : 24 * radial a (4*i-2) ≤ (8^i * radial a i)^4 := by linarith
  have hq := (radial_pos hpa (4*i-2)).le
  have hf := mul_le_mul hp hv (radial_pos hpa 2).le (by positivity)
  have hw := mul_le_mul_of_nonneg_right hf (show 0 ≤ 4 * radial a (4*i-2) by positivity)
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (i:ℝ)^4 by positivity)
  linarith [mul_nonneg (show 0 ≤ (i:ℝ)^4 by positivity) hq]

theorem scaleArc (p : Plan) {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ p.j) :
    (Real.pi/2*(2*i)/mass p i 0)^4 * (mass p 2 0 / mass p 0 2 * mass p (4*i-2) 0) ≤
      (5*(i:ℝ)*8^i)^4 := by
  let a := 1/(p.n:ℝ)
  let b := ((p.d:ℝ)-1)*a
  have ha : 1/2 ≤ a := shape_lower p
  have hu : a ≤ 1 := by rcases p.field with h|h <;> norm_num [a,h]
  have hpa : 0 < a := by linarith
  have hd : (4:ℝ) + 8*i ≤ p.d := by
    exact_mod_cast (show 4 + 8*i ≤ p.d by nlinarith [p.threshold])
  have hb : 0 < b := by unfold b; nlinarith
  have hD := add_pos hpa hb
  have h₁ := radialControl hD hb hi (by unfold b; nlinarith)
  have h₂ := angularRatio ha hu hi
  let k := 4*i-2
  have hm (j : ℕ) : mass p j 0 = radial a j / radial (a+b) j := by
    apply (eq_div_iff (radial_pos hD _).ne').mpr
    simpa only [Nat.add_zero,show radial b 0 = 1 by rfl,mul_one] using beta_radial hpa hb j 0
  have hv : mass p 0 2 = radial b 2 / radial (a+b) 2 := by
    apply (eq_div_iff (radial_pos hD _).ne').mpr
    simpa only [Nat.zero_add,show radial a 0 = 1 by rfl,one_mul] using beta_radial hpa hb 0 2
  rw [hm,hm,hm,hv,div_div_div_cancel_right₀ (radial_pos hD 2).ne']
  have h₃ := radial_pos hD i
  have h₄ := radial_pos hD k
  have h₅ := radial_pos hb 2
  have h₆ := radial_pos hpa i
  have h₇ := radial_pos hpa 2
  have h₈ := radial_pos hpa k
  change (Real.pi/2*(2*i)/(radial a i / radial (a+b) i))^4 *
    (radial a 2 / radial b 2 * (radial a k / radial (a+b) k)) ≤ _
  rw [div_div_eq_mul_div]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  have r := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (Real.pi/2*(2*i))^4 * radial a 2 * radial a k by positivity)
  have s := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ radial b 2 * radial (a+b) k by positivity)
  unfold k at *
  linarith only [r,s]

end ProjectiveMomentLifting.PlaneMoments
