import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite transport on two perpendicular trines. The second plane carries
another trine. Its labels are coupled to the first plane, not sampled independently. -/

noncomputable section

namespace ProjectiveMomentLifting.Transport

abbrev Plane := ℝ × ℝ
abbrev Block := Plane × Plane

def dot (p q : Plane) : ℝ := p.1 * q.1 + p.2 * q.2

def turn (p : Plane) : Plane := (-p.2, p.1)

def e : Plane := (1, 0)
def g : Plane := (-1/2, Real.sqrt 3 / 2)
def k : Plane := (-1/2, -Real.sqrt 3 / 2)

structure Trine where
  x : Plane
  y : Plane
  z : Plane
  xx : dot x x = 1
  yy : dot y y = 1
  zz : dot z z = 1
  xy : dot x y = -1/2
  xz : dot x z = -1/2
  yz : dot y z = -1/2

theorem dot_swap (p q : Plane) : dot p q = dot q p := by
  unfold dot
  ring

theorem dot_turn (p q : Plane) : dot (turn p) (turn q) = dot p q := by
  unfold dot turn
  dsimp
  ring

theorem turn_perp (p : Plane) : dot p (turn p) = 0 := by
  simp only [dot, turn]
  ring

def positive : Trine where
  x := e
  y := g
  z := k
  xx := by norm_num [dot, e]
  yy := by
    norm_num [dot, g]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  zz := by
    norm_num [dot, k]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  xy := by norm_num [dot, e, g]
  xz := by norm_num [dot, e, k]
  yz := by
    norm_num [dot, g, k]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

def Trine.rotate (t : Trine) : Trine :=
  ⟨turn t.x, turn t.y, turn t.z, (dot_turn _ _).trans t.xx,
   (dot_turn _ _).trans t.yy, (dot_turn _ _).trans t.zz,
   (dot_turn _ _).trans t.xy, (dot_turn _ _).trans t.xz, (dot_turn _ _).trans t.yz⟩

def Trine.cycle (t : Trine) : Trine :=
  ⟨t.y, t.z, t.x, t.yy, t.zz, t.xx, t.yz, (dot_swap _ _).trans t.xy,
    (dot_swap _ _).trans t.xz⟩

def inner4 (a b : Block) : ℝ := dot a.1 b.1 + dot a.2 b.2

def short : ℝ := Real.sqrt (1/3)
def long : ℝ := Real.sqrt (2/3)

theorem short_sq : short * short = 1/3 := Real.mul_self_sqrt (by norm_num)
theorem long_sq : long * long = 2/3 := Real.mul_self_sqrt (by norm_num)

def pureRow (a : Plane) : Block := (a, 0)
def small (a t : Plane) : Block := (short • a, (-long) • t)
def large (a t : Plane) : Block := (long • a, short • t)
def spare (t : Plane) : Block := (0, turn t)

theorem dot_scale (r : ℝ) (a b : Plane) : dot (r • a) b = r * dot a b := by
  simp [dot]
  ring

theorem dot_scale' (r : ℝ) (a b : Plane) : dot a (r • b) = r * dot a b := by
  rw [dot_swap, dot_scale, dot_swap b]

structure Frame where
  a : Block
  b : Block
  c : Block
  d : Block
  aa : inner4 a a = 1
  bb : inner4 b b = 1
  cc : inner4 c c = 1
  dd : inner4 d d = 1
  ab : inner4 a b = 0
  ac : inner4 a c = 0
  ad : inner4 a d = 0
  bc : inner4 b c = 0
  bd : inner4 b d = 0
  cd : inner4 c d = 0

@[simp] theorem dot_zero (a : Plane) : dot a 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (a : Plane) : dot 0 a = 0 := by simp [dot]

def A (u v t : Plane) (hu : dot u u = 1) (hv : dot v v = 1)
    (ht : dot t t = 1) (h : dot u v = 0) : Frame := by
  refine ⟨pureRow u, small v t, large v t, spare t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [-neg_smul, inner4, pureRow, small, large, spare, dot_scale, dot_scale',
      hu, hv, ht, h, turn_perp, dot_turn] <;> nlinarith [short_sq, long_sq]

def B (u t : Trine) : Frame := by
  refine ⟨small u.x t.y, small u.x t.z, large u.y t.x, large u.z t.x,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [-neg_smul, inner4, small, large, dot_scale, dot_scale', u.xx, u.yy, u.zz,
      u.xy, u.xz, u.yz, t.xx, t.yy, t.zz, t.yz, (dot_swap t.y t.x).trans t.xy,
      (dot_swap t.z t.x).trans t.xz]
    nlinarith [short_sq, long_sq]



def Frame.eval (r : Frame) (f : Block → ℝ) : ℝ :=
  f r.a + f r.b + f r.c + f r.d

/-- Two choices of the tail label different from the head label. -/
def pairA (u v t : Trine) (h : dot u.x v.x = 0) : List Frame :=
  [A u.x v.x t.y u.xx v.xx t.yy h, A u.x v.x t.z u.xx v.xx t.zz h]

def side (u v t : Trine) (hx : dot u.x v.x = 0) (hy : dot u.y v.y = 0)
    (hz : dot u.z v.z = 0) : List Frame :=
  pairA u v t hx ++ pairA u.cycle v.cycle t.cycle hy ++
  pairA u.cycle.cycle v.cycle.cycle t.cycle.cycle hz ++
  [B u t, B u.cycle t.cycle, B u.cycle.cycle t.cycle.cycle]

def plus (u t : Trine) : List Frame :=
  side u u.rotate t (turn_perp _) (turn_perp _) (turn_perp _)

def minus (u t : Trine) : List Frame :=
  side u.rotate u t ((dot_swap _ _).trans (turn_perp _))
    ((dot_swap _ _).trans (turn_perp _)) ((dot_swap _ _).trans (turn_perp _))

theorem counts (u t : Trine) : (plus u t).length = 9 ∧ (minus u t).length = 9 :=
  ⟨rfl, rfl⟩

def lift (u t : Trine) (F : Frame → ℝ) : ℝ :=
  (((plus u t).map F).sum - ((minus u t).map F).sum) / 6

def average (u : Trine) (f : Block → ℝ) : ℝ :=
  (f (pureRow u.x) + f (pureRow u.y) + f (pureRow u.z)) / 3

def target (u : Trine) (f : Block → ℝ) : ℝ :=
  average u f - average u.rotate f

theorem mass_zero (u t : Trine) : lift u t (fun _ => 1) = 0 := by
  simp [lift, List.map_const', counts u t |>.1, counts u t |>.2]

/- Each off-diagonal pair occurs once at each latitude on both sides.
The constant includes the common contribution of any extra coordinates. -/
set_option maxHeartbeats 800000 in
theorem transport (u t : Trine) (f : Block → ℝ) (c : ℝ) :
    lift u t (fun r => r.eval f + c) = target u f := by
  simp only [lift, plus, minus, side, pairA, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Frame.eval, A, B,
    Trine.rotate, Trine.cycle, target, average]
  ring

theorem list_bound {α : Type*} (l : List α) (F : α → ℝ) (C : ℝ)
    (h : ∀ a, |F a| ≤ C) : |(l.map F).sum| ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add (h a) ih).trans (by ring_nf; exact le_rfl))

theorem lift_bound (u t : Trine) (F : Frame → ℝ) (C : ℝ)
    (h : ∀ r, |F r| ≤ C) : |lift u t F| ≤ 3 * C := by
  have hp := list_bound (plus u t) F C h
  have hm := list_bound (minus u t) F C h
  rw [(counts u t).1] at hp
  rw [(counts u t).2] at hm
  unfold lift
  rw [abs_div, abs_of_pos (show (0:ℝ) < 6 by norm_num)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).2
  refine (abs_sub _ _).trans ((add_le_add hp hm).trans ?_)
  norm_num
  linarith




def Frame.row (r : Frame) : Fin 4 → Block := ![r.a, r.b, r.c, r.d]

theorem inner4_swap (p q : Block) : inner4 p q = inner4 q p := by
  unfold inner4
  rw [dot_swap p.1, dot_swap p.2]

theorem Frame.gram (r : Frame) (i j : Fin 4) :
    inner4 (r.row i) (r.row j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Frame.row, r.aa, r.bb, r.cc, r.dd, r.ab, r.ac, r.ad, r.bc, r.bd, r.cd,
      (inner4_swap r.b r.a).trans r.ab, (inner4_swap r.c r.a).trans r.ac,
      (inner4_swap r.d r.a).trans r.ad, (inner4_swap r.c r.b).trans r.bc,
      (inner4_swap r.d r.b).trans r.bd, (inner4_swap r.d r.c).trans r.cd]

abbrev Index (n : ℕ) := Fin 4 ⊕ Fin n

theorem dimension (n : ℕ) : Fintype.card (Index n) = 4 + n := by
  simp [Index]

open scoped ComplexConjugate

variable {K : Type*} [RCLike K] {n : ℕ}

def coords (v : Block) : Fin 4 → ℝ := ![v.1.1, v.1.2, v.2.1, v.2.2]

def embed (K : Type*) [RCLike K] (n : ℕ) (v : Block) : Index n → K
  | .inl j => ↑(coords v j)
  | .inr _ => 0

def extra (K : Type*) [RCLike K] (i : Fin n) : Index n → K
  | .inl _ => 0
  | .inr j => if i = j then 1 else 0

def extend (K : Type*) [RCLike K] (n : ℕ) (r : Frame) : Index n → Index n → K
  | .inl i => embed K n (r.row i)
  | .inr i => extra K i

def IsBasis (b : Index n → Index n → K) : Prop :=
  ∀ i j, (∑ l, conj (b i l) * b j l) = if i = j then 1 else 0

theorem embed_inner (p q : Block) :
    (∑ l, conj (embed K n p l) * embed K n q l) = (↑(inner4 p q) : K) := by
  rw [Fintype.sum_sum_type]
  simp [embed, Fin.sum_univ_succ, coords, inner4, dot, RCLike.conj_ofReal,
    RCLike.ofReal_add, RCLike.ofReal_mul, add_assoc]

theorem extend_basis (r : Frame) : IsBasis (extend K n r) := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [extend, embed_inner, Frame.gram, Sum.inl.injEq]
      split <;> simp
    | inr j => simp [extend, Fintype.sum_sum_type, embed, extra]
  | inr i =>
    cases j with
    | inl j => simp [extend, Fintype.sum_sum_type, embed, extra]
    | inr j =>
      simp [extend, Fintype.sum_sum_type, extra, apply_ite, ite_mul, eq_comm]

def basisSum (b : Index n → Index n → K) (f : (Index n → K) → ℝ) : ℝ :=
  ∑ i, f (b i)

theorem extend_sum (r : Frame) (f : (Index n → K) → ℝ) :
    basisSum (extend K n r) f =
      r.eval (f ∘ embed K n) + ∑ i : Fin n, f (extra K i) := by
  simp [basisSum, Fintype.sum_sum_type, extend, Fin.sum_univ_succ, Frame.row,
    Frame.eval, add_assoc]

theorem full_transport (u t : Trine) (f : (Index n → K) → ℝ) :
    lift u t (fun r => basisSum (extend K n r) f) = target u (f ∘ embed K n) := by
  simp only [extend_sum]
  exact transport _ _ _ _



/-- Column identities for the two-coordinate certificate. -/
theorem IsBasis.columns {b : Index n → Index n → K} (hb : IsBasis b)
    (j k : Index n) :
    (∑ i, b i j * conj (b i k)) = if j = k then 1 else 0 := by
  let M : Matrix (Index n) (Index n) K := fun i l => conj (b i l)
  let N : Matrix (Index n) (Index n) K := fun i l => b l i
  have h : M * N = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hb i l
  have h' := congrArg (fun x : Matrix (Index n) (Index n) K => x j k)
    (Matrix.mul_eq_one_comm.mp h)
  simpa only [Matrix.mul_apply, Matrix.one_apply, M, N] using h'

def head (v : Index n → ℂ) : ℂ × ℂ := (v (.inl 0), v (.inl 1))

theorem projected_frame {b : Index n → Index n → ℂ} (hb : IsBasis b) :
    (∑ i, ‖(head (b i)).1‖ ^ 2) = 1 ∧
    (∑ i, ‖(head (b i)).2‖ ^ 2) = 1 ∧
    (∑ i, (head (b i)).1 * conj (head (b i)).2) = 0 := by
  have col (j : Fin 4) : (∑ i, ‖b i (.inl j)‖ ^ 2) = 1 := by
    have h := hb.columns (.inl j) (.inl j)
    simpa only [if_pos rfl, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.one_re] using
      congrArg Complex.re h
  exact ⟨col 0, col 1, by simpa [head] using hb.columns (.inl 0) (.inl 1)⟩

abbrev Bases (K : Type*) [RCLike K] (n : ℕ) :=
  {b : Index n → Index n → K // IsBasis b}

def atom (K : Type*) [RCLike K] (n : ℕ) (r : Frame) : Bases K n :=
  ⟨extend K n r, extend_basis r⟩

/-- Signed atomic integration on ordered bases. -/
def plan (F : Bases K n → ℝ) : ℝ :=
  lift positive positive (fun r => F (atom K n r))

def TVBound {α : Type*} (L : (α → ℝ) → ℝ) (C : ℝ) : Prop :=
  ∀ (F : α → ℝ) (m : ℝ), 0 ≤ m → (∀ a, |F a| ≤ m) → |L F| ≤ C * m

theorem plan_bound : TVBound (plan (K := K) (n := n)) 3 := by
  intro F m _ h
  exact lift_bound _ _ _ _ (fun r => h (atom K n r))

theorem plan_transport (f : (Index n → K) → ℝ) :
    plan (fun b => basisSum b.val f) = target positive (f ∘ embed K n) :=
  full_transport positive positive f

theorem plan_mass : plan (fun _ : Bases K n => 1) = 0 :=
  mass_zero positive positive

/-- An ordered-basis test separating the two signs. Only the first row is needed. -/
def signTest (b : Bases K n) : ℝ :=
  let x := RCLike.re (b.val (.inl 0) (.inl 0))
  let y := RCLike.re (b.val (.inl 0) (.inl 1))
  if x = 0 ∨ x ^ 2 = 3 * y ^ 2 then -1 else 1

theorem signTest_bound (b : Bases K n) : |signTest b| ≤ 1 := by
  unfold signTest
  dsimp
  split <;> norm_num

def label (p : Plane) : ℝ :=
  if p.1 = 0 ∨ p.1 ^ 2 = 3 * p.2 ^ 2 then -1 else 1

theorem sign_atom (r : Frame) : signTest (atom K n r) = label r.a.1 := by
  simp [signTest, atom, extend, embed, Frame.row, coords, label]

theorem label_scale (p : Plane) : label (short • p) = label p := by
  have hn : short ≠ 0 := by
    intro h
    have := short_sq
    rw [h] at this
    norm_num at this
  have he : (short * p.1) ^ 2 = 3 * (short * p.2) ^ 2 ↔ p.1 ^ 2 = 3 * p.2 ^ 2 := by
    rw [mul_pow, mul_pow, mul_left_comm (3 : ℝ), mul_right_inj' (pow_ne_zero 2 hn)]
  simp [label, he, hn]



theorem labels :
    label e = 1 ∧ label g = 1 ∧ label k = 1 ∧
    label (turn e) = -1 ∧ label (turn g) = -1 ∧ label (turn k) = -1 := by
  norm_num [label, e, g, k, turn, div_pow, Real.sq_sqrt]

theorem plan_sign : plan (signTest (K := K) (n := n)) = 3 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := labels
  simp only [plan, lift, plus, minus, side, pairA, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sign_atom, A, B,
    Trine.rotate, Trine.cycle, positive, pureRow, small, label_scale,
    h₁, h₂, h₃, h₄, h₅, h₆]
  norm_num

theorem plan_tv :
    IsLeast {C : ℝ | TVBound (plan (K := K) (n := n)) C} 3 := by
  refine ⟨plan_bound, ?_⟩
  intro C h
  have hs := h signTest 1 (by norm_num) signTest_bound
  rw [plan_sign] at hs
  simpa using hs

/-- For the lower bound a competitor need only agree on the certificate.
No linearity or representation hypothesis is needed for this implication. -/
theorem lower_of_certificate (f : (Index n → K) → ℝ)
    (hb : ∀ b : Bases K n, |basisSum b.val f| ≤ 2)
    (hv : target positive (f ∘ embed K n) = 6)
    {L : (Bases K n → ℝ) → ℝ} {C : ℝ} (hL : TVBound L C)
    (he : L (fun b => basisSum b.val f) = target positive (f ∘ embed K n)) :
    3 ≤ C := by
  have h := hL _ 2 (by norm_num) hb
  rw [he, hv, abs_of_pos (by norm_num : (0:ℝ) < 6)] at h
  linarith

def Costs (K : Type*) [RCLike K] (n : ℕ) : Set ℝ :=
  {C | ∃ L : (Bases K n → ℝ) → ℝ, TVBound L C ∧
    ∀ g : (Index n → K) → ℝ,
      L (fun b => basisSum b.val g) = target positive (g ∘ embed K n)}

theorem optimal_of_certificate (f : (Index n → K) → ℝ)
    (hb : ∀ b : Bases K n, |basisSum b.val f| ≤ 2)
    (hv : target positive (f ∘ embed K n) = 6) :
    IsLeast (Costs K n) 3 := by
  refine ⟨⟨plan, plan_bound, plan_transport⟩, ?_⟩
  rintro C ⟨L, hL, he⟩
  exact lower_of_certificate f hb hv hL (he f)

def complexify (v : Index n → ℝ) : Index n → ℂ := fun i => ↑(v i)

theorem complexify_basis {b : Index n → Index n → ℝ} (hb : IsBasis b) :
    IsBasis (fun i => complexify (b i)) := by
  intro i j
  have h := congrArg Complex.ofReal (hb i j)
  simpa [complexify, apply_ite] using h

theorem complexify_embed (v : Block) :
    complexify (embed ℝ n v) = embed ℂ n v := by
  funext i
  cases i <;> simp [complexify, embed]

/-- The same two complex certificate facts also settle the real cost. -/
theorem optimal_real_of_complex_certificate (f : (Index n → ℂ) → ℝ)
    (hb : ∀ b : Bases ℂ n, |basisSum b.val f| ≤ 2)
    (hv : target positive (f ∘ embed ℂ n) = 6) :
    IsLeast (Costs ℝ n) 3 := by
  apply optimal_of_certificate (f ∘ complexify)
  · intro b
    exact hb ⟨_, complexify_basis b.property⟩
  · have he : (f ∘ complexify) ∘ embed ℝ n = f ∘ embed ℂ n := by
      funext v
      simp only [Function.comp_apply, complexify_embed]
    rw [he]
    exact hv

end ProjectiveMomentLifting.Transport
