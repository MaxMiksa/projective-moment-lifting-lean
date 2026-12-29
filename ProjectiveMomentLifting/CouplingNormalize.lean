import ProjectiveMomentLifting.CouplingQuadratic

noncomputable section
namespace ProjectiveMomentLifting.Coupling
open Quotient Cyclic Finite

/-- Restrict to the unit sphere before dividing by the radius. This
preserves measurability and gives global boundedness and evenness. -/
def normalize (f : Vec ℝ 3 → ℝ) (m r : ℝ) (x : JointBound.Space) :=
  if ‖x‖ = 1 then (f x - m/3)/r else 0

theorem normalized_fit {C : ℝ} (test : Tests C) {f : Vec ℝ 3 → ℝ} (hf : BorelRay f)
    {m r : ℝ} (hr : 0 < r) (h : ∀ U, Quotient.Basis U → |(∑ i, f (U i))-m| ≤ r) :
    C ∈ Errors (fun x => (f x-m/3)/r) := by
  have unit (x : JointBound.Space) (hx : ‖x‖ = 1) : UnitVec (x : Vec ℝ 3) := by
    have e : ‖x‖^2 = ∑ i, ‖x i‖^2 := by rw [PiLp.norm_sq_eq_of_L2]
    rw [hx,one_pow] at e
    exact e.symm
  have meas : Measurable (normalize f m r) := by
    have co : Continuous (fun x : JointBound.Space => (x : Vec ℝ 3)) :=
      continuous_pi fun i => (EuclideanSpace.proj i).continuous
    have mf : Measurable f := by
      rw [BorelSpace.measurable_eq (α := Vec ℝ 3)]
      exact hf.1
    exact Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
      (((mf.comp co.measurable).sub measurable_const).div_const r) measurable_const
  obtain ⟨M,hM⟩ := hf.2.1
  have bound : ∃ L : ℝ, ∀ x, |normalize f m r x| ≤ L := by
    refine ⟨(|M|+|m/3|)/r,fun x => ?_⟩
    unfold normalize
    split
    · rw [abs_div,abs_of_pos hr]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
        ((hM _ (unit x ‹_›)).trans (le_abs_self _)) le_rfl)) hr.le
    · rw [abs_zero]
      positivity
  have even (x) : normalize f m r (-x) = normalize f m r x := by
    simp only [normalize,norm_neg]
    split
    · have e : f ((-x : JointBound.Space) : Vec ℝ 3) = f (x : Vec ℝ 3) := by
        convert hf.2.2 _ (unit x ‹_›) (-1) (by norm_num) using 2
        ext i
        simp
      rw [e]
    · rfl
  have frames (A : Fin 3 → JointBound.Space) (ho : Orthonormal ℝ A) :
      |∑ i, normalize f m r (A i)| ≤ 1 := by
    simp only [normalize,ho.1,if_true,← Finset.sum_div,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      abs_div,abs_of_pos hr]
    rw [div_le_iff₀ hr,one_mul,show 3*m/3 = m by ring]
    exact h _ (Sampling.basis_of_orthonormal ho)
  apply quadratic_fit test.nonneg
  intro ι inst a b v hv eq
  have e := test _ meas bound even frames ι a b v hv eq
  simpa only [normalize,fun i => Sampling.vector_unit (hv i),if_true] using e

theorem fit {C : ℝ} (test : Tests C) {f : Vec ℝ 3 → ℝ} (hf : BorelRay f)
    {r : ℝ} (hr : 0 < r) (h : r ∈ Radii f) : C*r ∈ Errors f := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨A,ha,fitA⟩ := normalized_fit test hf hr hm
  refine ⟨affine A r (m/3),hermitian_affine ha _ _,fun x hx => ?_⟩
  rw [eval_affine _ _ _ hx,show f x - (r*Q A x + m/3) =
    ((f x-m/3)/r-Q A x)*r by field_simp; ring,abs_mul,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_right (fitA _ hx) hr.le

end ProjectiveMomentLifting.Coupling
