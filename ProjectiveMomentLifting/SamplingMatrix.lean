import ProjectiveMomentLifting.Sampling
import ProjectiveMomentLifting.Intervals

/-! Rank-one features and real quadratic forms in finite coordinates. -/
noncomputable section
namespace ProjectiveMomentLifting.Sampling
open Quotient Rates
open scoped ComplexConjugate InnerProductSpace

variable {K : Type*} [RCLike K] {d N : ℕ}

abbrev Space (K : Type*) [RCLike K] (d : ℕ) := EuclideanSpace K (Fin d)
abbrev Feature (K : Type*) [RCLike K] (d : ℕ) := EuclideanSpace K (Fin d × Fin d)

def vector (x : Vec K d) : Space K d := (WithLp.equiv 2 _).symm x

theorem vector_unit {x : Vec K d} (hx : UnitVec x) : ‖vector x‖ = 1 := by
  have e : ‖vector x‖^2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hx
  nlinarith [norm_nonneg (vector x)]

def feature (x : Space K d) : Feature K d :=
  (WithLp.equiv 2 _).symm fun ij => x ij.1 * conj (x ij.2)

theorem Q_add (A B : Square K d) (x : Vec K d) :
    Q (A + B) x = Q A x + Q B x := by
  simp [Q,add_mul,mul_add,Finset.sum_add_distrib]

theorem hermitian_add {A B : Square K d} (ha : Hermitian A) (hb : Hermitian B) :
    Hermitian (A + B) := by
  intro i j
  simp only [Pi.add_apply,map_add,← ha i j,← hb i j]

theorem Q_adjoint (A : Square K d) (x : Vec K d) :
    Q (fun i j => conj (A j i)) x = Q A x := by
  unfold Q
  rw [← RCLike.conj_re (∑ i, conj (x i) * ∑ j, A i j * x j)]
  congr 1
  simp only [map_sum,map_mul,starRingEnd_self_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem hermitian_part (A : Square K d) :
    ∃ B : Square K d, Hermitian B ∧ ∀ x, UnitVec x → Q B x = Q A x := by
  let S := A + (fun i j => conj (A j i))
  have hs : Hermitian S := by
    intro i j
    simp [S,add_comm]
  refine ⟨Finite.affine S (1/2) 0,Finite.hermitian_affine hs _ _,?_⟩
  intro x hx
  rw [Finite.eval_affine _ _ _ hx]
  unfold S
  rw [Q_add,Q_adjoint]
  ring

section
local instance featureReal : InnerProductSpace ℝ (Feature K d) :=
  InnerProductSpace.rclikeToReal K _

theorem feature_eval (x : Space K d) (w : Feature K d) :
    ⟪w,feature x⟫_ℝ = Q (fun i j => w (i,j)) x := by
  rw [real_inner_comm,real_inner_eq_re_inner K,PiLp.inner_apply,Fintype.sum_prod_type]
  unfold Q
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change w (i,j) * conj (x i * conj (x j)) = _
  rw [map_mul,starRingEnd_self_apply]
  ring

theorem feature_inner (x y : Space K d) :
    ⟪feature x,feature y⟫_ℝ = ‖⟪x,y⟫_K‖ ^ 2 := by
  rw [feature_eval, Q]
  have e : (∑ i, conj (y i) * ∑ j, feature x (i,j) * y j) =
      conj ⟪x,y⟫_K * ⟪x,y⟫_K := by
    rw [PiLp.inner_apply,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change conj (y i) * (x i * conj (x j) * y j) =
      conj (y i * conj (x i)) * (y j * conj (x j))
    rw [map_mul,starRingEnd_self_apply]
    ring
  rw [e,RCLike.mul_re,RCLike.norm_sq_eq_def,RCLike.conj_re,RCLike.conj_im]
  ring

theorem feature_unit {x : Space K d} (hx : ‖x‖ = 1) : ‖feature x‖ = 1 := by
  have h := feature_inner x x
  rw [real_inner_self_eq_norm_sq,inner_self_eq_norm_sq_to_K,hx,RCLike.ofReal_one,one_pow,norm_one] at h
  nlinarith [norm_nonneg (feature x)]

end
end ProjectiveMomentLifting.Sampling
