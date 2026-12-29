import ProjectiveMomentLifting.RealIntegral

noncomputable section
open Real
namespace ProjectiveMomentLifting.JointBound.Angular

set_option maxHeartbeats 4000000

abbrev P := List ℤ

def ev (x : ℝ) : P → ℝ
  | [] => 0
  | a :: l => a + x * ev x l

def plus : P → P → P
  | [], b => b
  | a :: l, [] => a :: l
  | a :: l, b :: k => (a+b) :: plus l k

def scale (z : ℤ) : P → P
  | [] => []
  | a :: l => z*a :: scale z l

def times : P → P → P
  | [], _ => []
  | a :: l, b => plus (scale a b) (0 :: times l b)

variable (x : ℝ)

@[simp] theorem ev_plus (a b : P) : ev x (plus a b) = ev x a + ev x b := by
  induction a generalizing b with
  | nil => simp [plus,ev]
  | cons a l ih => cases b <;> simp [plus,ev,ih] <;> ring

@[simp] theorem ev_scale (z : ℤ) (a : P) : ev x (scale z a) = z * ev x a := by
  induction a <;> simp_all [ev,scale]; ring

@[simp] theorem ev_times (a b : P) : ev x (times a b) = ev x a * ev x b := by
  induction a <;> simp_all [times, ev]; ring

abbrev Q := P × P
abbrev T := Q × Q

def qa (a b : Q) : Q := (plus a.1 b.1, plus a.2 b.2)
def qs (z : ℤ) (a : Q) : Q := (scale z a.1, scale z a.2)
def qm (a b : Q) : Q :=
  (plus (times a.1 b.1) (scale 3 (times a.2 b.2)),
   plus (times a.1 b.2) (times a.2 b.1))
def qe (a : Q) := ev x a.1 + √3 * ev x a.2

@[simp] theorem qe_add (a b : Q) : qe x (qa a b) = qe x a + qe x b := by
  simp [qe,qa]; ring
@[simp] theorem qe_scale (z : ℤ) (a : Q) : qe x (qs z a) = z * qe x a := by
  simp [qe,qs]; ring
@[simp] theorem qe_mul (a b : Q) : qe x (qm a b) = qe x a * qe x b := by
  simp [qe,qm]
  linear_combination -(ev x a.2 * ev x b.2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

def add (a b : T) : T := (qa a.1 b.1, qa a.2 b.2)
def sm (z : ℤ) (a : T) : T := (qs z a.1, qs z a.2)
def mul (a b : T) : T :=
  (qa (qm ([1,-1],[]) (qm a.1 b.1)) (qm ([0,1],[]) (qm a.2 b.2)),
   qa (qm a.1 b.2) (qm a.2 b.1))
def act (a b : T) : T :=
  (qa (qm a.1 b.1) (qm ([0,1],[]) (qm a.2 b.2)),
   qa (qm a.1 b.2) (qm ([1,-1],[]) (qm a.2 b.1)))

def oddEval (a : T) := cos x * qe (sin x ^ 2) a.1 + sin x * qe (sin x ^ 2) a.2
def evenEval (a : T) := qe (sin x ^ 2) a.1 + sin x * cos x * qe (sin x ^ 2) a.2

@[simp] theorem odd_add (a b : T) : oddEval x (add a b) = oddEval x a + oddEval x b := by
  simp [oddEval,add]; ring
@[simp] theorem odd_sm (z : ℤ) (a : T) : oddEval x (sm z a) = z * oddEval x a := by
  simp [oddEval,sm]; ring
@[simp] theorem even_add (a b : T) : evenEval x (add a b) = evenEval x a + evenEval x b := by
  simp [evenEval,add]; ring
@[simp] theorem even_sm (z : ℤ) (a : T) : evenEval x (sm z a) = z * evenEval x a := by
  simp [evenEval,sm]; ring

theorem unitCos : qe (sin x ^ 2) ([1,-1],[]) = cos x ^ 2 := by
  simp [qe,ev]; linarith [sin_sq_add_cos_sq x]
theorem unitSin : qe (sin x ^ 2) ([0,1],[]) = sin x ^ 2 := by simp [qe,ev]

@[simp] theorem even_mul (a b : T) : evenEval x (mul a b) = oddEval x a * oddEval x b := by
  simp only [evenEval,oddEval,mul,qe_add,qe_mul,unitCos,unitSin]; ring
@[simp] theorem odd_act (a b : T) : oddEval x (act a b) = evenEval x a * oddEval x b := by
  simp only [evenEval,oddEval,act,qe_add,qe_mul,unitCos,unitSin]; ring

def opow (a : T) : ℕ → T
  | 0 => a
  | n+1 => act (mul a a) (opow a n)

theorem odd_pow (a : T) (n : ℕ) : oddEval x (opow a n) = oddEval x a ^ (2*n+1) := by
  induction n with
  | zero => simp [opow]
  | succ n ih => rw [opow, odd_act, even_mul, ih, show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add]; ring

def alt (n : ℕ) : T :=
  add (add (add (opow (([2],[]),([],[])) n)
    (sm (-1) (opow (([],[1]),([-1],[])) n)))
    (opow (([1],[]),([],[-1])) n))
    (add (add (sm (-1) (opow (([],[]),([2],[])) n))
    (opow (([1],[]),([],[1])) n)) (sm (-1) (opow (([],[1]),([1],[])) n)))

def comb : List (ℤ × T) → T
  | [] => (([],[]),([],[]))
  | (z,a)::l => add (sm z a) (comb l)

@[simp] theorem odd_nil : oddEval x (comb []) = 0 := by simp [comb,oddEval,qe,ev]
theorem odd_cons (z : ℤ) (a : T) (l : List (ℤ × T)) :
    oddEval x (comb ((z,a)::l)) = z * oddEval x a + oddEval x (comb l) := by
  rw [comb, odd_add, odd_sm]

end ProjectiveMomentLifting.JointBound.Angular
