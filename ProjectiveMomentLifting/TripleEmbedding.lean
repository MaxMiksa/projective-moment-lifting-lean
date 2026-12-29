import ProjectiveMomentLifting.TripleSlots

noncomputable section
namespace ProjectiveMomentLifting.Triple
open scoped InnerProductSpace ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

abbrev Space := EuclideanSpace ℝ (Fin 3 × Fin 3)

def block (z : 𝕜) (a : ℝ) : Fin 3 → ℝ :=
  ![a,Real.sqrt 2 * RCLike.re z,Real.sqrt 2 * RCLike.im z]

theorem block_dot (z w : 𝕜) (a b : ℝ) :
    ∑ i, block z a i * block w b i = a*b + 2*RCLike.re (conj z*w) := by
  simp [Fin.sum_univ_three,block,RCLike.mul_re]
  linarith only [congrArg (fun t => t * RCLike.re z * RCLike.re w)
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)),congrArg (fun t => t * RCLike.im z * RCLike.im w)
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

variable (b : OrthonormalBasis (Fin 3) 𝕜 E)

def atom (x : E) : Space :=
  (WithLp.equiv 2 _).symm fun ij =>
    block (⟪b ij.1,x⟫_𝕜 * ⟪x,b (ij.1+1)⟫_𝕜) (‖⟪b ij.1,x⟫_𝕜‖^2) ij.2

theorem atom_dot (x y : E) : ⟪atom b x,atom b y⟫_ℝ = ‖⟪x,y⟫_𝕜‖^2 := by
  let z := fun i => ⟪x,b i⟫_𝕜 * ⟪b i,y⟫_𝕜
  have eq (i j) : conj (⟪b i,x⟫_𝕜 * ⟪x,b j⟫_𝕜) * (⟪b i,y⟫_𝕜 * ⟪y,b j⟫_𝕜) =
      z i * conj (z j) := by
    unfold z
    simp only [map_mul,inner_conj_symm]
    ring
  have diag (i) : ‖⟪b i,x⟫_𝕜‖^2 * ‖⟪b i,y⟫_𝕜‖^2 = RCLike.re (z i * conj (z i)) := by
    rw [RCLike.mul_conj,← RCLike.ofReal_pow,RCLike.ofReal_re]
    unfold z
    rw [norm_mul,mul_pow,norm_inner_symm (b i) x]
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  change (∑ i, ∑ j, block (⟪b i,y⟫_𝕜 * ⟪y,b (i+1)⟫_𝕜) (‖⟪b i,y⟫_𝕜‖^2) j *
    block (⟪b i,x⟫_𝕜 * ⟪x,b (i+1)⟫_𝕜) (‖⟪b i,x⟫_𝕜‖^2) j) = _
  have sum : ∑ i, z i = ⟪x,y⟫_𝕜 := b.sum_inner_mul_inner x y
  have rhs : ‖⟪x,y⟫_𝕜‖^2 = RCLike.re ((∑ i, z i)*conj (∑ i, z i)) := by
    rw [sum,RCLike.mul_conj,← RCLike.ofReal_pow,RCLike.ofReal_re]
  rw [rhs]
  simp_rw [mul_comm (block (⟪b _,y⟫_𝕜 * _) _ _) (block _ _ _),block_dot,eq,diag]
  simp only [Fin.sum_univ_three,show (0:Fin 3)+1 = 1 by decide,
    show (1:Fin 3)+1 = 2 by decide,show (2:Fin 3)+1 = 0 by decide,
    map_add,add_mul,mul_add,RCLike.mul_re,RCLike.conj_re,RCLike.conj_im]
  ring

end ProjectiveMomentLifting.Triple
