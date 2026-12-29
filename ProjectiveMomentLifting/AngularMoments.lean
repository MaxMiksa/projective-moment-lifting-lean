import ProjectiveMomentLifting.AngularDensity

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def den (p : ℝ × ℝ) := val (p.2*(1-p.2)) p.1 coeff

theorem cden : Continuous den := (cont_val coeff).comp
  (show Continuous (fun p : ℝ × ℝ => (p.2*(1-p.2),p.1)) by fun_prop)

theorem den_pos {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ den (t,s) := by
  unfold den
  rw [← coeff_eq,stretch_eq,pow_zero,one_mul]
  exact bands_pos _ _ ⟨mul_nonneg (by norm_num) (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)),
    by nlinarith [sq_nonneg (2*s-1)]⟩ ht _ _ _ weights_good

def m (n : ℕ) := ∫ s in (0:ℝ)..1, (s*(1-s))^n

theorem mstep (n : ℕ) : (4*(n:ℝ)+6)*m (n+1) = ((n:ℝ)+1)*m n := by
  let f (s : ℝ) := (2*s-1)*(s*(1-s))^(n+1)
  let g (s : ℝ) := (4*(n:ℝ)+6)*(s*(1-s))^(n+1)
  let h (s : ℝ) := ((n:ℝ)+1)*(s*(1-s))^n
  have cg : Continuous g := by unfold g; fun_prop
  have ch : Continuous h := by unfold h; fun_prop
  have d (s : ℝ) : HasDerivAt f (g s - h s) s := by
    unfold f g h
    have e := hasDerivAt_id' s
    convert (((e.const_mul 2).sub_const 1).mul ((e.mul (e.const_sub 1)).pow (n+1))) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ _ n]
    ring
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := f) (f' := fun s => g s - h s) (fun s _ => d s)
    ((cg.sub ch).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (ch.intervalIntegrable _ _)] at b
  unfold g h f at b
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at b
  simpa [m,sub_eq_zero] using b

theorem momentNext (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (a+n+1/2)*moment (n+1) a = (a+n)*moment n a := by
  induction n generalizing a with
  | zero => simp [moment]; field_simp; ring
  | succ n ih =>
    have e := ih (a+1) (by linarith)
    simp only [moment] at e ⊢
    push_cast
    rw [show a+(n+1:ℝ) = a+1+n by ring]
    linear_combination (a/(a+1/2))*e

def check (u v : ℕ → ℤ) : ℕ → ℤ → P → Bool
  | _,_,[] => true
  | n,w,z::l => decide (u n * z = v n * w) && check u v (n+1) z l

def table (f : ℕ → ℝ) (d : ℤ) : ℕ → P → Prop
  | _,[] => True
  | n,z::l => (z:ℝ) = d * f n ∧ table f d (n+1) l

theorem table_of_check {f : ℕ → ℝ} {u v : ℕ → ℤ}
    (hu : ∀ n, (u n : ℝ) ≠ 0)
    (step : ∀ n, (u n : ℝ)*f (n+1) = (v n : ℝ)*f n)
    (d : ℤ) (n : ℕ) (w : ℤ) (l : P) (h : (w:ℝ) = d * f n)
    (hc : check u v n w l = true) : table f d n (w::l) := by
  induction l generalizing n w with
  | nil => exact ⟨h,trivial⟩
  | cons z l ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    refine ⟨h,ih _ _ ?_ hc.2⟩
    apply mul_left_cancel₀ (hu n)
    have e := congrArg (fun z : ℤ => (z:ℝ)) hc.1
    push_cast at e
    rw [e,h]
    linear_combination -(d:ℝ)*step n

def integrate : P → Grid → P
  | w::l,p::k => plus (scale w p) (integrate l k)
  | _,_ => []

theorem uniform {d : ℤ} (n : ℕ) (w : P) (p : Grid) (hw : table m d n w)
    (hl : p.length ≤ w.length) (t : ℝ) :
    ev t (integrate w p) = d * ∫ s in (0:ℝ)..1, (s*(1-s))^n * val (s*(1-s)) t p := by
  induction p generalizing n w with
  | nil => cases w <;> simp [integrate,val,ev]
  | cons a l ih =>
    cases w with
    | nil => simp at hl
    | cons z w =>
      simp only [table] at hw
      simp at hl
      rw [integrate,ev_plus,ev_scale,ih _ _ hw.2 hl,hw.1]
      have factor (x a b : ℝ) : x^n * (a+x*b) = x^n*a+x^(n+1)*b := by rw [pow_succ]; ring
      simp_rw [val, factor]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const]
      · unfold m; ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · have h := (cont_val l).comp
          (show Continuous (fun s : ℝ => (s*(1-s),t)) by fun_prop)
        exact Continuous.intervalIntegrable (Continuous.mul (by fun_prop) h) _ _

def dot : P → P → ℤ
  | z::l,a::k => z*a + dot l k
  | _,_ => 0

theorem beta {d : ℤ} (n : ℕ) (w p : P) (hw : table (fun i => moment i (1/2)) d n w)
    (hl : p.length ≤ w.length) :
    (dot w p:ℝ) = d * ∫ t, t^n * ev t p ∂arcsine := by
  induction p generalizing n w with
  | nil => cases w <;> simp [dot,ev]
  | cons a l ih =>
    cases w with
    | nil => simp at hl
    | cons z w =>
      simp only [table] at hw
      simp at hl
      rw [dot,Int.cast_add,Int.cast_mul,ih _ _ hw.2 hl,hw.1]
      simp_rw [ev,mul_add,← mul_assoc,← pow_succ]
      have h := cont_ev l
      rw [betaAdd (by fun_prop) (by fun_prop),integral_mul_const,betaPower]
      ring

def flip : P → P
  | [] => []
  | z::l => plus [z] (times (flip l) [1,-1])

theorem flip_eval (t : ℝ) (p : P) : ev t (flip p) = ev (1-t) p := by
  induction p with
  | nil => rfl
  | cons a l ih => rw [flip,ev_plus,ev_times,ih]; simp only [ev]; push_cast; ring

end ProjectiveMomentLifting.JointBound.Sector
