import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Integer Horner certificates on rational intervals. -/
namespace ProjectiveMomentLifting.Cyclic
noncomputable section

def ev (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: l => a + x * ev x l

def combine (a b : ℤ) : List ℤ → List ℤ → List ℤ
  | [], q => q.map (b * ·)
  | p, [] => p.map (a * ·)
  | u :: p, v :: q => (a*u+b*v) :: combine a b p q

theorem ev_scale (x : ℝ) (a : ℤ) (p : List ℤ) :
    ev x (p.map (a * ·)) = a * ev x p := by
  induction p with
  | nil => simp [ev]
  | cons u p ih => simp only [List.map_cons, ev, Int.cast_mul, ih]; ring

theorem ev_combine (x : ℝ) (a b : ℤ) (p q : List ℤ) :
    ev x (combine a b p q) = a * ev x p + b * ev x q := by
  induction p generalizing q with
  | nil => simp [combine, ev, ev_scale]
  | cons u p ih =>
    cases q with
    | nil => simp [combine, ev_scale, ev]; ring
    | cons v q => simp only [combine, ev, Int.cast_add, Int.cast_mul, ih]; ring

def lin (a b : ℤ) (p : List ℤ) := combine a b p (0 :: p)

theorem ev_lin (x : ℝ) (a b : ℤ) (p : List ℤ) :
    ev x (lin a b p) = (a + b*x) * ev x p := by
  rw [lin, ev_combine, ev, Int.cast_zero]
  ring

def transform (a b h : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: p =>
    let z := transform a b h p
    let d := lin h h z.2
    (combine 1 c (lin a b z.1) d, d)

theorem transform_spec (x t : ℝ) (a b h : ℤ) (hd : 0 < (h:ℝ) + h*x)
    (ht : t * (h + h*x) = a + b*x) (p : List ℤ) :
    let z := transform a b h p
    0 < ev x z.2 ∧ ev x z.1 = ev t p * ev x z.2 := by
  induction p with
  | nil => simp [transform, ev]
  | cons c p ih =>
    simp only [transform, ev_combine, ev_lin, ev, Int.cast_one]
    refine ⟨mul_pos hd ih.1, ?_⟩
    rw [ih.2, ← ht]
    ring

def valid (a b h : ℤ) (p : List ℤ) : Bool :=
  (transform a b h p).1.all (fun i => decide (0 ≤ i))

theorem ev_pos (x : ℝ) (hx : 0 ≤ x) (q : List ℤ)
    (hq : q.all (fun i => decide (0 ≤ i)) = true) : 0 ≤ ev x q := by
  induction q with
  | nil => simp [ev]
  | cons i q ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact add_nonneg (Int.cast_nonneg.mpr hq.1) (mul_nonneg hx (ih hq.2))

theorem interval (a b h : ℤ) (p : List ℤ) (hv : valid a b h p = true)
    (t : ℝ) (hh : 0 < (h:ℝ)) (ha : a ≤ t*h) (hb : t*h < b) :
    0 ≤ ev t p := by
  let x := (t*h-a)/(b-t*h)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  have hd : 0 < (h:ℝ) + h*x := by positivity
  have ht : t * (h + h*x) = a + b*x := by
    have e : x * (b-t*h) = t*h-a := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
    linarith
  obtain ⟨hd', he⟩ := transform_spec x t a b h hd ht p
  have e := ev_pos x hx _ (show (transform a b h p).1.all _ = true from hv)
  rw [he] at e
  exact nonneg_of_mul_nonneg_left e hd'

theorem closed_unit (p : List ℤ) (hp : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 ≤ ev t p)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ ev t p := by
  have hc : Continuous (fun x => ev x p) := by
    clear hp
    induction p with
    | nil => exact continuous_const
    | cons c p ih => exact continuous_const.add (continuous_id.mul ih)
  have hs : Set.Ico (0:ℝ) 1 ⊆ {x | 0 ≤ ev x p} := fun x hx => hp x hx.1 hx.2
  have h := closure_minimal hs (isClosed_le continuous_const hc)
  rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)] at h
  exact h ht

end
end ProjectiveMomentLifting.Cyclic
