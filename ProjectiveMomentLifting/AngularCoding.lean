import ProjectiveMomentLifting.AngularPacking

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Cq := Code × Code
abbrev Ct := Cq × Cq
def rq (a : Q) (b : Cq) : Prop := Represents a.1 b.1 ∧ Represents a.2 b.2
def rel (a : T) (b : Ct) : Prop := rq a.1 b.1 ∧ rq a.2 b.2
def embed (a : T) : Ct :=
  ((pack a.1.1,pack a.1.2),(pack a.2.1,pack a.2.2))

theorem embed_ok (a : T) : rel a (embed a) :=
  ⟨⟨pack_ok _,pack_ok _⟩,⟨pack_ok _,pack_ok _⟩⟩

def ca (a b : Cq) : Cq := (cp a.1 b.1,cp a.2 b.2)
def cz (z : ℤ) (a : Cq) : Cq := (cs z a.1,cs z a.2)
def cm (a b : Cq) : Cq :=
  (cp (ct a.1 b.1) (cs 3 (ct a.2 b.2)),cp (ct a.1 b.2) (ct a.2 b.1))

theorem ra {a b : Q} {u v : Cq} (h : rq a u) (k : rq b v) :
    rq (qa a b) (ca u v) := ⟨rp h.1 k.1,rp h.2 k.2⟩
theorem rz (z : ℤ) {a : Q} {u : Cq} (h : rq a u) :
    rq (qs z a) (cz z u) := ⟨rs z h.1,rs z h.2⟩
theorem rm {a b : Q} {u v : Cq} (h : rq a u) (k : rq b v) :
    rq (qm a b) (cm u v) :=
  ⟨rp (rt h.1 k.1) (rs 3 (rt h.2 k.2)),rp (rt h.1 k.2) (rt h.2 k.1)⟩

def sumC (a b : Ct) : Ct := (ca a.1 b.1,ca a.2 b.2)
def scaleC (z : ℤ) (a : Ct) : Ct := (cz z a.1,cz z a.2)
def cc : Cq := (pack [1,-1],pack [])
def ss : Cq := (pack [0,1],pack [])
def mulC (a b : Ct) : Ct :=
  (ca (cm cc (cm a.1 b.1)) (cm ss (cm a.2 b.2)),ca (cm a.1 b.2) (cm a.2 b.1))
def actC (a b : Ct) : Ct :=
  (ca (cm a.1 b.1) (cm ss (cm a.2 b.2)),ca (cm a.1 b.2) (cm cc (cm a.2 b.1)))

variable {a b : T} {u v : Ct}

theorem rc : rq ([1,-1],[]) cc := ⟨pack_ok _,pack_ok _⟩
theorem rd : rq ([0,1],[]) ss := ⟨pack_ok _,pack_ok _⟩
theorem radd (h : rel a u) (k : rel b v) : rel (add a b) (sumC u v) :=
  ⟨ra h.1 k.1,ra h.2 k.2⟩
theorem rscale (z : ℤ) (h : rel a u) : rel (sm z a) (scaleC z u) :=
  ⟨rz z h.1,rz z h.2⟩
theorem rmul (h : rel a u) (k : rel b v) : rel (mul a b) (mulC u v) :=
  ⟨ra (rm rc (rm h.1 k.1)) (rm rd (rm h.2 k.2)),ra (rm h.1 k.2) (rm h.2 k.1)⟩
theorem ract (h : rel a u) (k : rel b v) : rel (act a b) (actC u v) :=
  ⟨ra (rm h.1 k.1) (rm rd (rm h.2 k.2)),ra (rm h.1 k.2) (rm rc (rm h.2 k.1))⟩

def opC (a : T) : ℕ → Ct
  | 0 => embed a
  | n+1 => actC (mulC (embed a) (embed a)) (opC a n)

theorem rop (a : T) (n : ℕ) : rel (opow a n) (opC a n) := by
  induction n with
  | zero => exact embed_ok a
  | succ n ih => exact ract (rmul (embed_ok _) (embed_ok _)) ih

def altC (n : ℕ) : Ct :=
  sumC (sumC (sumC (opC (([2],[]),([],[])) n)
    (scaleC (-1) (opC (([],[1]),([-1],[])) n)))
    (opC (([1],[]),([],[-1])) n))
    (sumC (sumC (scaleC (-1) (opC (([],[]),([2],[])) n))
    (opC (([1],[]),([],[1])) n)) (scaleC (-1) (opC (([],[1]),([1],[])) n)))

theorem ralt (n : ℕ) : rel (alt n) (altC n) :=
  radd (radd (radd (rop _ _) (rscale _ (rop _ _))) (rop _ _))
    (radd (radd (rscale _ (rop _ _)) (rop _ _)) (rscale _ (rop _ _)))

def passes (a : Code) (p : P) : Bool :=
  decide (a.1 = enc p ∧ a.2 + size p < radix)

def fits (u : Ct) (a : T) : Bool :=
  (passes u.1.1 a.1.1 && passes u.1.2 a.1.2) &&
  (passes u.2.1 a.2.1 && passes u.2.2 a.2.2)

theorem pass_sound {p q : P} {c : Code} (h : Represents p c) (k : passes c q = true)
    (x : ℝ) : ev x p = ev x q := by
  simp only [passes,decide_eq_true_eq] at k
  exact unique _ _ (h.1.trans k.1) (lt_of_le_of_lt (add_le_add_right h.2 _) k.2) _

theorem fit_sound (h : rel a u) (k : fits u b = true) (x : ℝ) : evenEval x a = evenEval x b := by
  simp only [fits,Bool.and_eq_true] at k
  simp only [evenEval,qe,pass_sound h.1.1 k.1.1,pass_sound h.1.2 k.1.2,
    pass_sound h.2.1 k.2.1,pass_sound h.2.2 k.2.2]

end ProjectiveMomentLifting.JointBound.Sector
