import ProjectiveMomentLifting.RealTestHaar
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Uniform density of linear powers on the sphere. -/
noncomputable section
namespace ProjectiveMomentLifting.JointBound.LinearPowers
open Set Filter
open scoped RealInnerProductSpace

set_option maxHeartbeats 1500000

abbrev K := Metric.sphere (0 : Space) 1
abbrev A := C(K, ℝ)

def lin (x : Space) : A :=
  ⟨fun y => ⟪x, (y : Space)⟫, continuous_const.inner continuous_subtype_val⟩

def powers : Set A := {f | ∃ (x : Space) (n : ℕ), f = lin x ^ n}
def P : Submodule ℝ A := Submodule.span ℝ powers
def M : Submodule ℝ A := P.topologicalClosure

theorem mem (x : Space) (n : ℕ) : lin x ^ n ∈ M :=
  P.le_topologicalClosure (Submodule.subset_span ⟨x,n,rfl⟩)

theorem tangent (a b : A) (n : ℕ) :
    HasDerivAt (fun t : ℝ => (a + t • b)^(n+1))
      (((n:ℝ)+1) • (b*a^n)) 0 := by
  have d : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a)
  induction n with
  | zero => simpa using d
  | succ n ih =>
    simp only [pow_succ (a + _ • b) (n+1)]
    convert ih.mul d using 1
    ext y
    simp [pow_succ]
    ring

/-- Difference quotients of pure powers generate multiplication by a linear form. -/
theorem product (x y : Space) (n : ℕ) : lin y * lin x ^ n ∈ M := by
  have h (t : ℝ) : (lin x + t • lin y)^(n+1) ∈ M := by
    rw [show lin x + t • lin y = lin (x + t • y) by
      ext z
      change ⟪x,(z : Space)⟫ + t * ⟪y,(z : Space)⟫ = ⟪x+t • y,(z : Space)⟫
      rw [inner_add_left,real_inner_smul_left]]
    exact mem _ _
  apply (M.smul_mem_iff (show (n:ℝ)+1 ≠ 0 by positivity)).mp
  apply P.isClosed_topologicalClosure.mem_of_tendsto (tangent (lin x) (lin y) n).tendsto_slope_zero
  exact Eventually.of_forall fun t => M.smul_mem _ (M.sub_mem (h _) (h _))

theorem lin_mul (y : Space) (f : A) (hf : f ∈ M) : lin y * f ∈ M := by
  have h : (P : Set A) ⊆ (fun g => lin y * g) ⁻¹' (M : Set A) := by
    intro g hg
    change lin y * g ∈ M
    change g ∈ Submodule.span ℝ powers at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x,n,rfl⟩ := hg
      exact product x y n
    | zero => rw [mul_zero]; exact M.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact M.smul_mem c ha
  exact closure_minimal h (P.isClosed_topologicalClosure.preimage
    (continuous_const.mul continuous_id)) hf

def multipliers : Subalgebra ℝ A where
  carrier := {a | ∀ f ∈ M, a * f ∈ M}
  add_mem' := by
    intro a b ha hb f hf
    rw [add_mul]
    exact M.add_mem (ha f hf) (hb f hf)
  mul_mem' := by
    intro a b ha hb f hf
    rw [mul_assoc]
    exact ha _ (hb _ hf)
  zero_mem' := by intro f _; rw [zero_mul]; exact M.zero_mem
  one_mem' := by intro f hf; rwa [one_mul]
  algebraMap_mem' := by
    intro c f hf
    rw [← Algebra.smul_def]
    exact M.smul_mem c hf

theorem separates : multipliers.SeparatesPoints := by
  intro p q hpq
  let x := (p : Space) - (q : Space)
  refine ⟨lin x, ⟨lin x,lin_mul x,rfl⟩,?_⟩
  intro he
  change ⟪x, (p : Space)⟫ = ⟪x, (q : Space)⟫ at he
  have h : ⟪x,x⟫ = 0 := by
    change ⟪x, (p : Space) - (q : Space)⟫ = 0
    rw [inner_sub_right,he,sub_self]
  rw [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at h
  exact hpq (Subtype.ext (sub_eq_zero.mp h))

theorem dense (f : A) : f ∈ M := by
  have h : (multipliers : Set A) ⊆ (M : Set A) := by
    intro a ha
    have h1 : (1:A) ∈ M := by simpa using mem 0 0
    simpa using ha 1 h1
  have hf : f ∈ multipliers.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints multipliers separates]
    exact Algebra.mem_top
  exact closure_minimal h P.isClosed_topologicalClosure hf

end ProjectiveMomentLifting.JointBound.LinearPowers
