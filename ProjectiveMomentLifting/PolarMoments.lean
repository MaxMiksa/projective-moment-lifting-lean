import ProjectiveMomentLifting.JointBound

noncomputable section
open Real Set MeasureTheory
namespace ProjectiveMomentLifting.JointBound.Spherical
open RealIntegral

set_option maxHeartbeats 1200000

def J (m n : ℕ) := ∫ r in (0:ℝ)..1, r^(2*m) * (1-r^2)^n

theorem parts (m n : ℕ) :
    (2*(m:ℝ)+1) * J m (n+1) = (2*n+2) * J (m+1) n := by
  let f := fun r : ℝ => r^(2*m+1) * (1-r^2)^(n+1)
  let g := fun r : ℝ => (2*(m:ℝ)+1) * (r^(2*m) * (1-r^2)^(n+1))
  let h := fun r : ℝ => (2*(n:ℝ)+2) * (r^(2*(m+1)) * (1-r^2)^n)
  have d : ∀ r : ℝ, HasDerivAt f (g r - h r) r := by
    intro r
    unfold f g h
    convert ((hasDerivAt_id' r).pow (2*m+1)).mul
      (((hasDerivAt_id' r).pow 2).const_sub (1:ℝ) |>.pow (n+1)) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have ig := (show Continuous g by unfold g; fun_prop).intervalIntegrable 0 1 (μ := volume)
  have ih := (show Continuous h by unfold h; fun_prop).intervalIntegrable 0 1 (μ := volume)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
    (f' := fun r => g r - h r) (fun r _ => d r) (ig.sub ih)
  rw [intervalIntegral.integral_sub ig ih] at e
  simp [f,g,h,intervalIntegral.integral_const_mul,sub_eq_zero] at e
  exact e

theorem split (m n : ℕ) : J m n = J m (n+1) + J (m+1) n := by
  unfold J
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem first (m n : ℕ) :
    (2*(m:ℝ)+2*n+3)*J (m+1) n = (2*m+1)*J m n := by
  rw [split m n]
  linear_combination -parts m n

theorem second (m n : ℕ) :
    (2*(m:ℝ)+2*n+3)*J m (n+1) = (2*n+2)*J m n := by
  rw [split m n]
  linear_combination parts m n

theorem momentStep (n : ℕ) (a : ℝ) :
    moment (n+1) a = (a+n)/(a+n+1/2) * moment n a := by
  induction n generalizing a with
  | zero => simp [moment]
  | succ n ih =>
    rw [moment, ih (a+1), moment]
    push_cast
    rw [show a+1+n = a+(n+1) by ring]
    ring

theorem arcStep (n : ℕ) :
    (2*(n:ℝ)+2)*moment (n+1) (1/2) = (2*n+1)*moment n (1/2) := by
  rw [momentStep]
  field_simp
  ring

theorem swap (m n : ℕ) :
    J m n * moment n (1/2) = J n m * moment m (1/2) := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih =>
      apply mul_left_cancel₀ (show 2*(n:ℝ)+3 ≠ 0 by positivity)
      have h := second 0 n
      have k := first n 0
      push_cast at h k
      linear_combination moment (n+1) (1/2) * h + J 0 n * arcStep n +
        (2*(n:ℝ)+1)*ih - moment 0 (1/2)*k
  | succ m ih =>
    apply mul_left_cancel₀ (show 2*(m:ℝ)+2*n+3 ≠ 0 by positivity)
    linear_combination moment n (1/2)*first m n + (2*(m:ℝ)+1)*ih n -
      moment (m+1) (1/2)*second n m - J n m * arcStep m

theorem cosine (n : ℕ) :
    (∫ x in (0:ℝ)..π, cos x ^ (2*n)) = π * moment n (1/2) := by
  induction n with
  | zero => simp [moment,intervalIntegral.integral_const]
  | succ n ih =>
    rw [Nat.mul_succ, integral_cos_pow, ih, sin_pi, sin_zero]
    push_cast
    have h := arcStep n
    field_simp
    linear_combination -π * h

end ProjectiveMomentLifting.JointBound.Spherical
