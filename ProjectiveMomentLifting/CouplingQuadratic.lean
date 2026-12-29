import ProjectiveMomentLifting.CouplingCompact
import ProjectiveMomentLifting.CouplingLaws

noncomputable section
namespace ProjectiveMomentLifting.Coupling
open Quotient Cyclic

def readings : Square ℝ 3 →ₗ[ℝ] (Sampling.Point ℝ 3 → ℝ) where
  toFun A x := Q A x.val
  map_add' A B := by
    funext x
    exact Sampling.Q_add A B x.val
  map_smul' r A := by
    funext x
    simp [Q,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

theorem constant_reading (x : Sampling.Point ℝ 3) :
    readings (Finite.affine 0 0 1) x = 1 := by
  change Q _ x.val = _
  rw [Finite.eval_affine _ _ _ x.property,zero_mul,zero_add]

theorem product_reading (x : Sampling.Point ℝ 3) (j k : Fin 3) :
    readings (fun a b => if a = j ∧ b = k then 1 else 0) x = x.val j * x.val k := by
  change Q (fun a b => if a = j ∧ b = k then 1 else 0) x.val = _
  simp [Q,ite_mul,Finset.mul_sum,ite_and]

/-- An equal-moment estimate gives a single symmetric quadratic fit on
the entire sphere, without any continuity assumption on the test. -/
theorem quadratic_fit {C : ℝ} (hC : 0 ≤ C) (g : Vec ℝ 3 → ℝ)
    (test : ∀ (ι : Type) [Fintype ι] (a b : Law ι) (v : ι → Vec ℝ 3),
      (∀ i, UnitVec (v i)) → EqualMoment a b v →
      |∑ i, ((a.w i-b.w i)/2)*g (v i)| ≤ C) : C ∈ Errors g := by
  have bound (ι : Type) [Fintype ι] (x : ι → Sampling.Point ℝ 3) (c : ι → ℝ)
      (ann : ∀ A, ∑ i, c i * readings A (x i) = 0) :
      |∑ i, c i * g (x i).val| ≤ C * ∑ i, |c i| := by
    refine signed (fun i => (x i).val) (fun i => g (x i).val)
      (fun a b => test ι a b _ (fun i => (x i).property)) c ?_ ?_
    · simpa only [constant_reading,mul_one] using ann (Finite.affine 0 0 1)
    · intro j k
      simpa only [product_reading] using ann (fun a b => if a = j ∧ b = k then 1 else 0)
  obtain ⟨A,hA⟩ := global_fit readings (fun x => g x.val) hC bound
  obtain ⟨B,hB,e⟩ := Sampling.hermitian_part A
  refine ⟨B,hB,fun x hx => ?_⟩
  rw [e _ hx]
  exact hA ⟨x,hx⟩

end ProjectiveMomentLifting.Coupling
