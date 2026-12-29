import ProjectiveMomentLifting.GramAlgebra
import ProjectiveMomentLifting.JointBound

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096



abbrev Grid := List P

def val (x y : ℝ) : Grid → ℝ
  | [] => 0
  | p::l => ev y p + x * val x y l

def merge : Grid → Grid → Grid
  | [], l => l
  | p::l, [] => p::l
  | p::l,q::k => plus p q :: merge l k

def power : ℕ → P
  | 0 => [1]
  | n+1 => times [1,-1] (power n)

def block (p : P) : P → Grid
  | [] => []
  | z::l => scale z p :: block p l

def bands : ℕ → Grid → Grid
  | _, [] => []
  | n,p::l => merge (block p (power n)) ([] :: bands (n-1) l)

def row : ℕ → P → P
  | _, [] => []
  | n,z::l => plus (scale z (power n)) (0 :: row (n-1) l)

def good : Grid → Bool
  | [] => true
  | p::l => p.all (fun z => 0 ≤ z) && good l

def convertRows : ℕ → Grid → Grid
  | _, [] => []
  | n,p::l => row n p :: convertRows (n+1) l

variable (x y : ℝ)

@[simp] theorem merge_eq (p q : Grid) : val x y (merge p q) = val x y p + val x y q := by
  induction p generalizing q with
  | nil => simp [merge,val]
  | cons a l ih => cases q <;> simp [merge,val,ih] <;> ring

@[simp] theorem power_eq (n : ℕ) : ev x (power n) = (1-x)^n := by
  induction n <;> simp_all [power,ev,pow_succ]; ring

@[simp] theorem block_eq (p q : P) : val x y (block p q) = ev y p * ev x q := by
  induction q <;> simp_all [val,ev,block]; ring

theorem row_pos (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) (p : P)
    (hp : p.all (fun z => 0 ≤ z) = true) : 0 ≤ ev y (row n p) := by
  induction p generalizing n with
  | nil => simp [row,ev]
  | cons z l ih =>
    simp at hp
    simp only [row,ev_plus,ev_scale,power_eq,ev,Int.cast_zero,zero_add]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hp.1) (pow_nonneg (sub_nonneg.mpr hy.2) _))
      (mul_nonneg hy.1 (ih _ (by simpa using hp.2)))

theorem bands_pos (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (n m : ℕ) (p : Grid) (hp : good p = true) :
    0 ≤ val x y (bands n (convertRows m p)) := by
  induction p generalizing n m with
  | nil => simp [bands,convertRows,val]
  | cons a l ih =>
    simp only [good,Bool.and_eq_true] at hp
    simp only [convertRows,bands,merge_eq,block_eq,power_eq,val,ev,zero_add]
    exact add_nonneg (mul_nonneg (row_pos y hy m a hp.1) (pow_nonneg (sub_nonneg.mpr hx.2) _))
      (mul_nonneg hx.1 (ih _ _ hp.2))

theorem cont_ev (p : P) : Continuous (fun x => ev x p) := by
  induction p <;> simp only [ev] <;> fun_prop

theorem cont_val (p : Grid) : Continuous (fun z : ℝ × ℝ => val z.1 z.2 p) := by
  induction p with
  | nil => simp only [val]; fun_prop
  | cons a l ih => exact ((cont_ev a).comp continuous_snd).add (continuous_fst.mul ih)

def homogeneous : ℕ → P → Grid
  | _, [] => []
  | n,z::l => merge (block [z] (power n)) ((homogeneous (n-1) l).map (0 :: ·))

def liftGrid : ℕ → Grid → Grid
  | _, [] => []
  | n,p::l => merge (homogeneous n p) ([] :: liftGrid (n+1) l)

def valid : ℕ → Grid → Bool
  | _, [] => true
  | n,p::l => decide (p.length ≤ n+1) && valid (n+1) l

def substitute : ℕ → Grid → Grid
  | _, [] => []
  | n,p::l => times (power n) p :: substitute (n+1) l

theorem shift_eq (p : Grid) :
    val x y (p.map (0 :: ·)) = y * val x y p := by
  induction p <;> simp_all [val,ev]; ring

theorem homogeneous_eq (n : ℕ) (p : P) (hp : p.length ≤ n+1) :
    val x ((1-x)*y) (homogeneous n p) = (1-x)^n * ev y p := by
  induction p generalizing n with
  | nil => simp [homogeneous,val,ev]
  | cons a l ih =>
    simp only [homogeneous,merge_eq,block_eq,power_eq,shift_eq,ev]
    cases n with
    | zero =>
      simp at hp
      simp [hp,homogeneous,val,ev]
    | succ n =>
      rw [ih _ (by simp at hp; omega), Nat.succ_sub_one, pow_succ]
      ring

theorem lift_eq (n : ℕ) (p : Grid) (hp : valid n p = true) :
    (1-x)^n * val (x*(1-x)) y p = val x ((1-x)*y) (liftGrid n p) := by
  induction p generalizing n with
  | nil => simp [liftGrid,val]
  | cons a l ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hp
    rw [liftGrid,merge_eq,homogeneous_eq _ _ _ _ hp.1,val,val,ev,← ih _ hp.2,pow_succ]
    ring

theorem sub_eq (n : ℕ) (p : Grid) :
    val x y (substitute n p) = (1-y)^n * val ((1-y)*x) y p := by
  induction p generalizing n with
  | nil => simp [substitute,val]
  | cons a l ih =>
    rw [substitute,val,ev_times,power_eq,ih,val,pow_succ]
    ring


def stretch : ℕ → Grid → Grid
  | _, [] => []
  | n,p::l => scale (4^n) p :: stretch (n+1) l

theorem stretch_eq (n : ℕ) (p : Grid) :
    val x y (stretch n p) = 4^n * val (4*x) y p := by
  induction p generalizing n with
  | nil => simp [stretch,val]
  | cons a l ih =>
    rw [stretch,val,ev_scale,ih,val,pow_succ]
    push_cast
    ring

end ProjectiveMomentLifting.JointBound.Sector
