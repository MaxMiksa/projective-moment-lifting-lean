import ProjectiveMomentLifting.AngularBridge
import ProjectiveMomentLifting.AngularPolar
import ProjectiveMomentLifting.AngularOperations

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def seq : ℕ → ℕ → List T
  | _,0 => []
  | i,n+1 => alt i :: seq (i+1) n

def evaluate (x z : ℝ) : List T → ℝ
  | [] => 0
  | a::l => oddEval x a + z * evaluate x z l

theorem eval_acc (x z : ℝ) (a : T) (p : P) (l : List T) :
    evaluate x z (accumulate a p l) = oddEval x a * ev z p + evaluate x z l := by
  induction p generalizing l with
  | nil => simp [accumulate,ev]
  | cons b p ih =>
    cases l <;> simp only [accumulate,evaluate,ih,odd_add,odd_sm,ev] <;> ring

def wave (n : ℕ) (z c : ℝ) (p : Grid) := c^(2*n+1) * val (c^2) z p

theorem wave_eq (n : ℕ) (z c : ℝ) (p : P) (l : Grid) :
    wave n z c (p::l) = c^(2*n+1) * ev z p + wave (n+1) z c l := by
  unfold wave
  rw [val,show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add]
  ring

theorem transform_eq (x z : ℝ) (hx : x ∈ Icc (0:ℝ) (π/6))
    (p : Grid) (n m : ℕ) (hl : p.length = m+1) :
    evaluate x z (transform (seq n (m+1)) (weight m p) []) =
      (12*4^(n+m)) * alternate (fun i => wave n z |cos (x+i*(π/6))| p) := by
  rw [sectorSigns hx (fun c => wave n z c p)]
  induction m generalizing n p with
  | zero =>
    match p with
    | [] => simp at hl
    | [a] =>
      simp only [seq,weight,transform,eval_acc,evaluate,ev_scale,odd_alt,wave,val,
        Nat.add_zero,pow_zero,Int.cast_one]
      rw [pow_add,pow_mul]
      norm_num
      ring
    | a::b::l => simp at hl
  | succ m ih =>
    cases p with
    | nil => simp at hl
    | cons a p =>
      simp at hl
      rw [seq]
      simp only [weight,transform,eval_acc,ev_scale,odd_alt,wave_eq,
        Nat.succ_sub_one]
      rw [ih p (n+1) hl,show n+(m+1) = n+1+m by omega,pow_add (4:ℝ) (n+1) m,
        pow_succ (4:ℝ) n,pow_add (2:ℝ) (2*n) 1,pow_mul,show (2:ℝ)^2=4 by norm_num]
      push_cast
      ring

theorem projected (x r : ℝ) (hx : x ∈ Icc (0:ℝ) (π/6)) (hr : r ∈ Icc (0:ℝ) 1) :
    (12*4^64)*projection x r = √(1-r^2) *
      evaluate x (r^2) (transform (seq 0 65) (weight 64 radials) []) := by
  rw [transform_eq x _ hx _ 0 64 (by decide +kernel),Nat.zero_add]
  have h (i : ℕ) : liftU (polar x r i) =
      √(1-r^2) * wave 0 (r^2) |cos (x+i*(π/6))| radials := by
    unfold liftU polar wave
    dsimp
    rw [mul_pow,sq_sqrt (by nlinarith [hr.1,hr.2] : 0 ≤ 1-r^2),← radials_eq,
      sub_eq,pow_zero,one_mul,pow_one]
    ring
  simp only [projection,alternate,h]
  ring

end ProjectiveMomentLifting.JointBound.Sector
