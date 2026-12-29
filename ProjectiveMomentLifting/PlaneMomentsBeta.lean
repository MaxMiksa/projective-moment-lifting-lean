import ProjectiveMomentLifting.HigherLiftWave
import ProjectiveMomentLifting.PlaneMomentsRadial

/-! Mixed beta moments in radial normalization. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory HigherBeta

theorem radial_pos {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < radial a i := by
  induction i with
  | zero => simp [radial]
  | succ i ih => rw [radial]; positivity

theorem beta_radial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    (∫ t, monomial k l t ∂Beta.law a b) * radial (a+b) (k+l) =
      radial a k * radial b l := by
  induction l with
  | zero =>
    induction k with
    | zero => simp [monomial,radial,Beta.mass ha hb]
    | succ k ih =>
      have hm := mixed_tilt ha hb k 0
      have ht := hm.2 (fun t => t)
      rw [Beta.mean (by positivity) (by positivity)] at ht
      have he (t : ℝ) : monomial k 0 t * t = monomial (k+1) 0 t := by
        simp [monomial,pow_succ]
      simp_rw [he] at ht
      have h := (div_eq_div_iff (by positivity) hm.1.ne').mp ht
      simp only [Nat.add_zero,Nat.cast_zero,add_zero] at ih h ⊢
      simp only [radial] at ih ⊢
      calc
        _ = ((∫ t, monomial (k+1) 0 t ∂Beta.law a b) * (a+k+b)) *
            radial (a+b) k * 2 := by ring
        _ = _ := by rw [← h,mul_assoc (a+k),ih]; ring
  | succ l ih =>
    have hm := mixed_tilt ha hb k l
    have ht := hm.2 (fun t => 1-t)
    have hp : 0 < a+k := by positivity
    have hq : 0 < b+l := by positivity
    have hu := Beta.tilt_right hp hq (fun _ => 1)
    rw [Beta.mass hp (by positivity)] at hu
    simp only [mul_one] at hu
    rw [ht,div_mul_div_comm,eq_div_iff (mul_ne_zero hq.ne' hm.1.ne')] at hu
    have he (t : ℝ) : monomial k l t * (1-t) = monomial k (l+1) t := by
      simp [monomial,pow_succ,mul_assoc]
    simp_rw [he] at hu
    rw [← Nat.add_assoc,radial,radial,Nat.cast_add]
    calc
      _ = ((a+k+(b+l))*(∫ t, monomial k (l+1) t ∂Beta.law a b)) *
            radial (a+b) (k+l) * 2 := by ring
      _ = _ := by rw [← hu,one_mul,mul_assoc (b+l),ih]; ring

theorem radial_one (i : ℕ) : radial 1 i = 2^i * (i.factorial:ℝ) := by
  induction i with
  | zero => simp [radial]
  | succ i ih =>
    rw [radial,ih,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring

theorem radial_half (i : ℕ) :
    radial (1/2) i * (2^i * (i.factorial:ℝ)) = (2*i).factorial := by
  induction i with
  | zero => simp [radial]
  | succ i ih =>
    rw [radial,pow_succ,Nat.factorial_succ,show 2*(i+1) = (2*i+1)+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    rw [← ih]
    ring

end ProjectiveMomentLifting.PlaneMoments
