/-!
# Exact verification of signed partitions

The index i represents a part of length n*i+1. Both signs use the same
denominator before elevation. A depth-nine binary tree adds the weighted
multiplicities in logarithmic time per part. The bound on total length
ensures that no two admissible indices share a leaf.
-/
namespace ProjectiveMomentLifting.Elevated

abbrev Rows := List (Nat × List Nat)

inductive Tree where
  | leaf (w : Nat)
  | fork (a b : Tree)
  deriving BEq

open Tree

def zero : Nat → Tree
  | 0 => leaf 0
  | n+1 => fork (zero n) (zero n)

def insert (i w : Nat) : Tree → Tree
  | leaf v => leaf (v+w)
  | fork a b => if i%2 == 0 then fork (insert (i/2) w a) b
    else fork a (insert (i/2) w b)

def row (w : Nat) : List Nat → Tree → Tree
  | [], t => t
  | i::is, t => insert i w (row w is t)

def tally : Rows → Tree → Tree
  | [], t => t
  | (w,l)::r, t => row w l (tally r t)

def vector : List Nat → Nat → Tree
  | [], _ => zero 9
  | w::l, i => insert i w (vector l (i+1))

def mass : Rows → Nat
  | [] => 0
  | (w,_) :: r => w + mass r

def checkRows (n : Nat) (d s : Nat) : Rows → Bool
  | [] => true
  | (_,p) :: r => decide (2 ≤ p.length) && decide (p.length ≤ d) &&
      (n*p.sum+p.length == s) && checkRows n d s r

def step (n : Nat) (s : Nat) : List Nat → Nat → Nat → List Nat
  | [], _, c => [c]
  | w :: l, i, c =>
    (c + (s-(n*i+1))*w) :: step n s l (i+1) ((n*i+1)*w)

def raiseBy (n : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, l => l
  | h+1, s, l => raiseBy n h (s+n) (step n s l 0 0)

def factor (n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | h+1, s => s * factor n h (s+n)

def check (n : Nat) (d t h x y z P N : Nat) (p r : Rows) : Bool :=
  decide (t+n*h ≤ n*512) && decide (h+3 ≤ 512) &&
  checkRows n d (t+n*h) p && checkRows n d (t+n*h) r &&
  (mass p == P * factor n h t) && (mass r == N * factor n h t) &&
  (tally p (vector (raiseBy n h t [x,0,0]) 0) == tally r (vector (raiseBy n h t [0,y,z]) 0))

def Certified (n d t h x y z P N : Nat) : Prop :=
  ∃ p r, check n d t h x y z P N p r = true

end ProjectiveMomentLifting.Elevated
