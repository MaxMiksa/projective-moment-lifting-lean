import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic

namespace ProjectiveMomentLifting.Orbit

abbrev Q := Nat × Nat
abbrev Point := Q × Q

structure Params where
  p : Nat
  k : Nat
  r : Nat
  s : Nat
  t : Nat
  u : Nat
  pairing : Bool
  modulus : Nat
  codes : Nat
  masks : List Nat
  guardZ : List Nat

def emb (n : Nat) : Q := (n, 0)
def add (p : Nat) (x y : Q) : Q := ((x.1+y.1)%p, (x.2+y.2)%p)
def neg (p : Nat) (x : Q) : Q := ((p-x.1)%p, (p-x.2)%p)
def scale (p n : Nat) (x : Q) : Q := ((n*x.1)%p, (n*x.2)%p)
def mul (p : Nat) (x y : Q) : Q :=
  ((x.1*y.1+5*x.2*y.2)%p, (x.1*y.2+x.2*y.1)%p)
def square (p : Nat) (x : Q) := mul p x x
def bar (p : Nat) (x : Q) : Q := (x.1, (p-x.2)%p)

def curve (p : Nat) (x y : Q) : Bool :=
  y == add p (emb 2) (scale p 3 x) ||
  square p (add p (emb 1) y) == scale p 3 (mul p x y)

def Params.seed (c : Params) (i : Nat) : Nat :=
  if i == 0 then 2 else if i == 1 then (2+2*c.r)%c.p else
  if i == 2 then (5+c.s)%c.p else 4*(1+c.t)^2*c.u%c.p

def Params.z (c : Params) (i : Nat) : Nat :=
  c.seed (i/c.k) * 4^(i%c.k) % c.p

def Params.valid (c : Params) : Bool :=
  let p := c.p
  4 < p && 0 < c.k && c.r^2%p == 3 && c.s^2%p == 33 &&
  (2*c.t^3+2*c.t^2)%p == (4*c.t+3)%p && (2+3*c.t)*c.u%p == 1 &&
  4^c.k%p == 1

structure Witness where
  invA : Nat
  rootA : Q
  rootB : Q
  norms : List Nat

def rotated (p z : Nat) (w d : Q) : Point :=
  let x := scale p ((3*p+1)/4) (add p (add p w (emb (3*z))) (scale p 2 d))
  (x, add p (add p w (emb z)) (neg p x))

def triple (p z : Nat) (w d : Q) : List Point :=
  [(w,emb z), rotated p z w d, rotated p z w (neg p d)]

def bTriple (p z : Nat) (r : Q) : List Point :=
  let vi := scale p ((p+1)/2) (add p (emb (3*z+p-2)) (neg p r))
  triple p z (scale p ((1+z)^2) vi) (scale p (1+z) (add p (emb 1) vi))

def images (p z : Nat) (w : Witness) : List Point :=
  triple p z (emb ((1+z)^2*w.invA%p)) (scale p ((1+z)*w.invA) w.rootA) ++
  bTriple p z w.rootB ++ bTriple p z (neg p w.rootB)

def rootsOK (p z : Nat) (w : Witness) : Bool :=
  (2+3*z)*w.invA%p == 1 && w.rootA.1 < p && w.rootA.2 < p &&
  w.rootB.1 < p && w.rootB.2 < p &&
  square p w.rootA == emb (3*z*(2+3*z)%p) &&
  square p w.rootB == emb (3*z*(3*z+p-4)%p)

def test (ms : List Nat) (x : Nat) : Bool :=
  ms.all fun m => ((m >>> (5 + x % (32768 + m%32))) % 2) == 1

def key (q : Point) := q.1.1 + 31*q.2.1
def inside (c : Params) (q : Point) := test c.masks (key q)

def target (c : Params) (q : Point) (n : Nat) : Point :=
  if c.pairing then
    (q.1, mul c.p (square c.p (add c.p (emb 1) q.1)) (scale c.p n (bar c.p q.2)))
  else (q.2,q.1)

def bounded (p : Nat) (x : Q) : Bool := x.1 < p && x.2 < p
def canonical (p : Nat) (q : Point) : Bool := bounded p q.1 && bounded p q.2

def safe (c : Params) (q : Point) (n : Nat) : Bool :=
  let v := target c q n
  canonical c.p q && canonical c.p v && inside c q && !inside c v && !curve c.p v.1 v.2 &&
  (if c.pairing then mul c.p q.2 (scale c.p n (bar c.p q.2)) == emb 1
   else !test c.guardZ q.1.1)

def scan (c : Params) : List Point → List Nat → Bool
  | [], _ => true
  | q::qs, ns => safe c q (ns.headD 0) && scan c qs ns.tail

def code (c : Params) (x : Nat) := (c.codes >>> (9*(x%c.modulus)))%512

def row (c : Params) (i : Nat) (w : Witness) : Bool :=
  let z := c.z i
  z != 0 && code c z == i && (c.pairing || test c.guardZ z) &&
  rootsOK c.p z w && scan c (images c.p z w) w.norms

def block (c : Params) : Nat → List Witness → Bool
  | _, [] => true
  | i, w::ws => row c i w && block c (i+1) ws


def Covered (c : Params) (l u : Nat) : Prop :=
  ∀ i, l ≤ i → i < u → ∃ w, row c i w = true

theorem block_cover {c : Params} {l u : Nat} {ws : List Witness}
    (h : block c l ws = true) (e : l + ws.length = u) : Covered c l u := by
  subst u
  induction ws generalizing l with
  | nil => intro i a b; simp at b; omega
  | cons w ws ih =>
    simp only [block, Bool.and_eq_true] at h
    intro i a b
    simp only [List.length_cons] at b
    by_cases he : i = l
    · exact ⟨w, he.symm ▸ h.1⟩
    exact ih (l := l+1) h.2 i (by omega) (by omega)

theorem Covered.join {c : Params} {l m u : Nat}
    (a : Covered c l m) (b : Covered c m u) : Covered c l u := by
  intro i il iu
  by_cases h : i < m
  · exact a i il h
  exact b i (by omega) iu

end ProjectiveMomentLifting.Orbit
