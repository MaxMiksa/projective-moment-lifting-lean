import ProjectiveMomentLifting.JointBound
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
open Real Set MeasureTheory
namespace ProjectiveMomentLifting.JointBound.Spherical

set_option maxHeartbeats 1200000

abbrev Plane := ℝ × ℝ
abbrev UnitSquare := Icc (0:ℝ) 1 × Icc (0:ℝ) 1

def coords (p : UnitSquare) : Plane := (p.1,p.2)

def mono (a : ℝ) (m n : ℕ) (p : Plane) := a * p.1^(2*m) * p.2^n

inductive Poly : (Plane → ℝ) → Prop
  | term (a : ℝ) (m n : ℕ) : Poly (mono a m n)
  | sum {f g : Plane → ℝ} : Poly f → Poly g → Poly (fun p => f p + g p)

variable {f g : Plane → ℝ}

theorem Poly.cont (h : Poly f) : Continuous f := by
  induction h with
  | term => unfold mono; fun_prop
  | sum _ _ hf hg => exact hf.add hg

theorem Poly.prod (hf : Poly f) (hg : Poly g) : Poly (fun p => f p * g p) := by
  induction hf with
  | sum _ _ h k =>
    simp only [add_mul]
    exact .sum h k
  | term a m n =>
    induction hg with
    | sum _ _ h k =>
      simp only [mul_add]
      exact .sum h k
    | term b i j =>
      convert Poly.term (a*b) (m+i) (n+j) using 1
      funext p
      unfold mono
      ring

theorem constant (a : ℝ) : Poly (fun _ => a) := by
  simpa [show mono a 0 0 = fun _ => a by funext p; simp [mono]] using Poly.term a 0 0

def algebra : Subalgebra ℝ C(UnitSquare,ℝ) where
  carrier := {F | ∃ f, Poly f ∧ ∀ p, F p = f (coords p)}
  add_mem' := by
    rintro F G ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_,hf.sum hg,fun p => congrArg₂ (· + ·) (ef p) (eg p)⟩
  mul_mem' := by
    rintro F G ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_,hf.prod hg,fun p => congrArg₂ (· * ·) (ef p) (eg p)⟩
  zero_mem' := ⟨_,constant 0,fun _ => rfl⟩
  one_mem' := ⟨_,constant 1,fun _ => rfl⟩
  algebraMap_mem' a := ⟨_,constant a,fun _ => rfl⟩

theorem separates : algebra.SeparatesPoints := by
  intro p q hpq
  have c : Continuous coords := by unfold coords; fun_prop
  by_cases h : p.1 = q.1
  · let F : C(UnitSquare,ℝ) := ⟨_, (Poly.term 1 0 1).cont.comp c⟩
    refine ⟨F, ⟨F, ⟨_,Poly.term 1 0 1,fun _ => rfl⟩,rfl⟩, ?_⟩
    change mono 1 0 1 (coords p) ≠ mono 1 0 1 (coords q)
    simp only [mono, coords, pow_zero, pow_one, one_mul, mul_zero]
    exact fun e => hpq (Prod.ext h (Subtype.ext e))
  · let F : C(UnitSquare,ℝ) := ⟨_, (Poly.term 1 1 0).cont.comp c⟩
    refine ⟨F, ⟨F, ⟨_,Poly.term 1 1 0,fun _ => rfl⟩,rfl⟩, ?_⟩
    change mono 1 1 0 (coords p) ≠ mono 1 1 0 (coords q)
    simp only [mono,coords,mul_one,pow_zero,one_mul]
    intro e
    apply h
    exact Subtype.ext (by nlinarith [p.1.property.1,q.1.property.1])

theorem approximate (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ g, Poly g ∧ ∀ p : Plane, p.1 ∈ Icc (0:ℝ) 1 → p.2 ∈ Icc (0:ℝ) 1 →
      |f p - g p| ≤ ε := by
  let F : C(UnitSquare,ℝ) := ⟨_,hf.comp (show Continuous coords by unfold coords; fun_prop)⟩
  have h : F ∈ algebra.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints algebra separates]
    exact Algebra.mem_top
  obtain ⟨G,hG,hFG⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (algebra : Set C(UnitSquare,ℝ)) from h) ε he
  obtain ⟨g,hg,eg⟩ := hG
  refine ⟨g,hg,?_⟩
  intro p hp hq
  let q : UnitSquare := (⟨p.1,hp⟩,⟨p.2,hq⟩)
  have e := (ContinuousMap.dist_apply_le_dist (f := F) (g := G) q).trans hFG.le
  rw [Real.dist_eq, eg] at e
  exact e

end ProjectiveMomentLifting.JointBound.Spherical
