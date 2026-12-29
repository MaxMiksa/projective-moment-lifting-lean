import ProjectiveMomentLifting.OddResidual

/-!
# Encoding finite mixtures of Dirichlet rows

The first component of each row is its weight in units of ten to
the power minus thirteen. For each slot the other first parameters
must sum to its second parameter. Equal slots are combined before
computing the square integral. The balance equation fixes the
coefficient of the unshifted Beta law from the net row weight.
-/

noncomputable section
namespace ProjectiveMomentLifting.Odd
open MeasureTheory Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev Rows := List (ℕ × List Slot)
def total (l : List Slot) := (l.map fun p => p.1+1).sum
def valid (d : ℕ) : Rows → Bool
  | [] => true
  | (_,l)::r => decide (2 ≤ l.length) && decide (l.length ≤ d) &&
      l.all (fun p => p.1+1+2*(p.2+1) == total l) && valid d r

def mass : Rows → ℕ
  | [] => 0
  | (w,_)::r => w + mass r

def insertAtom (w : ℕ) (p : Slot) : Cloud → Cloud
  | [] => [(w,p)]
  | (v,q)::l => if p=q then (w+v,q)::l else (v,q)::insertAtom w p l

def addList (w : ℕ) : List Slot → Cloud → Cloud
  | [], k => k
  | p::l, k => insertAtom w p (addList w l k)

def collect : Rows → Cloud → Cloud
  | [], k => k
  | (w,l)::r, k => addList w l (collect r k)

def score : Rows → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | (w,l)::r, f => w*(l.map fun p => avg p f).sum + score r f

theorem value_insert (w : ℕ) (p : Slot) (l : Cloud) (f : ℝ → ℝ) :
    value (insertAtom w p l) f = w*avg p f + value l f := by
  induction l with
  | nil => simp [insertAtom,value]
  | cons a l ih =>
    obtain ⟨v,q⟩ := a
    by_cases h : p = q
    · simp [insertAtom,h,value]; ring
    · simp [insertAtom,h,value,ih]; ring

theorem value_add (w : ℕ) (l : List Slot) (k : Cloud) (f : ℝ → ℝ) :
    value (addList w l k) f = w*(l.map fun p => avg p f).sum + value k f := by
  induction l with
  | nil => simp [addList]
  | cons p l ih =>
    rw [addList,value_insert,ih,List.map_cons,List.sum_cons]
    ring

theorem value_collect (r : Rows) (k : Cloud) (f : ℝ → ℝ) :
    value (collect r k) f = score r f + value k f := by
  induction r with
  | nil => simp [collect,score]
  | cons a l ih =>
    obtain ⟨w,p⟩ := a
    rw [collect,value_add,ih,score,add_assoc]

def unit : ℕ := 10000000000000
def error : ℕ := 400000000
def target (d : ℕ) : ℕ := (d+2)*5000000000000
def baseSlot (d : ℕ) : Slot := (0,d/2-1)
def highSlot (d : ℕ) : Slot := (2,d/2-1)

structure Certificate (d A U : ℕ) (P N : Rows) : Prop where
  pos : valid d P = true
  neg : valid d N = true
  balance : A + d*mass P = d*(15000000000000+mass N)
  cost : unit + mass P + mass N + 6*error ≤ U
  small : Small (collect N [(target d,highSlot d)]) (collect P [(A,baseSlot d)]) error

end ProjectiveMomentLifting.Odd
