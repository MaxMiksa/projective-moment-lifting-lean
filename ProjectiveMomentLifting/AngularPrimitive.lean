import ProjectiveMomentLifting.AngularGrid

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def plain (n : ℕ) (p : P) :=
  ∫ x in (0:ℝ)..π/6, sin x^(2*n) * ev (sin x^2) p

def crossed (n : ℕ) (p : P) :=
  ∫ x in (0:ℝ)..π/6, (sin x^(2*n+1)*cos x) * ev (sin x^2) p

theorem plain_step (n : ℕ) (z : ℤ) (l : P) :
    plain n (z::l) = z*sineMoment n + plain (n+1) l := by
  have e (x : ℝ) : sin x^(2*n) * ev (sin x^2) (z::l) =
      z*sin x^(2*n) + sin x^(2*(n+1)) * ev (sin x^2) l := by
    rw [ev,Nat.mul_add,pow_add]; ring
  unfold plain sineMoment
  simp_rw [e]
  have h := cont_ev l
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem crossed_step (n : ℕ) (z : ℤ) (l : P) :
    crossed n (z::l) = z*((1/2:ℝ)^(2*n+2)/(2*n+2)) + crossed (n+1) l := by
  have e (x : ℝ) : sin x^(2*n+1)*cos x * ev (sin x^2) (z::l) =
      z*(sin x^(2*n+1)*cos x) + sin x^(2*(n+1)+1)*cos x * ev (sin x^2) l := by
    rw [ev,show 2*(n+1)+1=2*n+1+2 by omega,pow_add]; ring
  unfold crossed
  simp_rw [e]
  have h := cont_ev l
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,mixedMoment]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def certify (d b : ℤ) : ℕ → ℤ → ℤ → P → P → Bool
  | _,u,v,[],[] => decide (u = b ∧ v = 0)
  | n,u,v,z::l,w::k =>
    decide ((2*(n:ℤ)+1)*w = d*z+u) &&
    certify d b (n+1) ((2*(n:ℤ)+2)*w) (4*v-w) l k
  | _,_,_,_,_ => false

theorem certify_sound (d b : ℤ) (n : ℕ) (u v : ℤ) (p k : P)
    (h : certify d b n u v p k = true) :
    d * plain n p + u*sineMoment n =
      (v:ℝ)*(1/2:ℝ)^(2*n)*√3 + b*sineMoment (n+p.length) := by
  induction p generalizing k n u v with
  | nil =>
    cases k with
    | nil =>
      simp [certify] at h
      simp [h.1,h.2,plain,ev]
    | cons => simp [certify] at h
  | cons z l ih =>
    cases k with
    | nil => simp [certify] at h
    | cons w k =>
      simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at h
      have e := ih _ _ _ _ h.2
      have a := congrArg (fun i : ℤ => (i:ℝ)) h.1
      push_cast at a e
      rw [plain_step,List.length_cons,show n+(l.length+1)=n+1+l.length by omega]
      have s := (eq_div_iff (by positivity : (2*(n:ℝ)+2) ≠ 0)).mp (sineStep n)
      rw [Nat.mul_add,pow_add] at e
      rw [pow_add] at s
      linear_combination e - (w:ℝ)*s - sineMoment n * a

def mixedCheck (d : ℤ) : ℕ → ℤ → P → P → Bool
  | _,u,[],[] => decide (u = 0)
  | n,u,z::l,w::k => decide ((2*(n:ℤ)+2)*w = d*z) &&
    mixedCheck d (n+1) (4*u-w) l k
  | _,_,_,_ => false

theorem mixed_sound (d : ℤ) (n : ℕ) (u : ℤ) (p k : P)
    (h : mixedCheck d n u p k = true) :
    d * crossed n p = (u:ℝ)*(1/2:ℝ)^(2*n) := by
  induction p generalizing k n u with
  | nil =>
    cases k <;> simp [mixedCheck] at h
    simp [h,crossed,ev]
  | cons z l ih =>
    cases k with
    | nil => simp [mixedCheck] at h
    | cons w k =>
      simp only [mixedCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      have e := ih _ _ _ h.2
      have a := congrArg (fun i : ℤ => (i:ℝ)) h.1
      push_cast at a e
      rw [Nat.mul_add,pow_add] at e
      rw [crossed_step,mul_add,← mul_assoc,← a,e,pow_add]
      field_simp
      ring

theorem even_integral (p : T) :
    (∫ x in (0:ℝ)..π/6, evenEval x p) =
      plain 0 p.1.1 + √3 * plain 0 p.1.2 +
      (crossed 0 p.2.1 + √3 * crossed 0 p.2.2) := by
  have e (x : ℝ) : evenEval x p =
      ev (sin x^2) p.1.1 + √3 * ev (sin x^2) p.1.2 +
      (sin x*cos x * ev (sin x^2) p.2.1 + √3 * (sin x*cos x * ev (sin x^2) p.2.2)) := by
    simp only [evenEval,qe]; ring
  have a := cont_ev p.1.1
  have b := cont_ev p.1.2
  have c := cont_ev p.2.1
  have d := cont_ev p.2.2
  simp_rw [e]
  unfold plain crossed
  simp only [Nat.mul_zero,pow_zero,one_mul,zero_add,pow_one]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end ProjectiveMomentLifting.JointBound.Sector
