import ProjectiveMomentLifting.Simultaneous
import Mathlib.Algebra.Polynomial.Roots

/-! A sequence on a moment curve meets each projective hyperplane
a bounded number of times. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open ProjectiveModel Grouped Polynomial
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _

def curve (k : ℕ) := ∑ i : Fin p.d, (k:𝕜)^i.val • b i

def poly (y : E) : Polynomial 𝕜 :=
  ∑ i : Fin p.d, C (ip y (b i)) * X^i.val

theorem pairing (k : ℕ) (y : E) : ip y (curve b k) = (poly b y).eval (k:𝕜) := by
  simp only [curve,poly,inner_sum,inner_smul_right,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem nonzero {y : E} (hy : ‖y‖ = 1) : poly b y ≠ 0 := by
  intro h
  have he (i : Fin p.d) : ip y (b i) = 0 := by
    have hh := congrArg (fun f : Polynomial 𝕜 => f.coeff i.val) h
    simp only [poly,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj,coeff_zero] at hh
    simpa using hh
  have hr := b.sum_sq_norm_inner y
  have hj (i) : ip (b i) y = 0 := by rw [← inner_conj_symm (𝕜 := 𝕜) (b i) y,he,map_zero]
  simp_rw [hj] at hr
  simp [hy] at hr

theorem hits {y : E} (hy : ‖y‖ = 1) {n : ℕ} (k : Fin n → ℕ) (hk : Function.Injective k) :
    ∃ s : Finset (Fin n), s.card ≤ p.d ∧ ∀ i, ip y (curve b (k i)) = 0 → i ∈ s := by
  classical
  let s := Finset.univ.filter (fun i => ip y (curve b (k i)) = 0)
  refine ⟨s,?_,fun i h => Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
  let r (i) := (k i : 𝕜)
  have hi : Function.Injective r := Nat.cast_injective.comp hk
  rw [← Finset.card_image_of_injective s hi]
  refine (card_le_degree_of_subset_roots (p := poly b y) ?_).trans ?_
  · intro z hz
    obtain ⟨i,his,rfl⟩ := Finset.mem_image.mp hz
    rw [mem_roots (nonzero b hy),IsRoot.def]
    exact (pairing b _ _).symm.trans (Finset.mem_filter.mp his).2
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact i.isLt.le)

def axis (k : ℕ) : Rays c :=
  project c ((‖curve b k‖:𝕜)⁻¹ • curve b k)

theorem curve_ne (k : ℕ) : curve b k ≠ 0 := by
  let j : Fin p.d := ⟨0,by have := p.valid; omega⟩
  intro h
  have e := congrArg (fun y => ip (b j) y) h
  have eq (i) : ip (b j) (b i) = if i = j then 1 else 0 := by
    split_ifs with hi
    · subst i
      simp [inner_self_eq_norm_sq_to_K,b.norm_eq_one]
    · exact b.inner_eq_zero (Ne.symm hi)
  simp only [curve,inner_sum,inner_smul_right,eq,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,inner_zero_right] at e
  simp [j] at e

theorem orthogonal {k : ℕ} {y : E} (h : ip y (axis b c k).val = 0) :
    ip y (curve b k) = 0 := by
  have hk := curve_ne b k
  obtain ⟨z,hz,hz'⟩ := c.hs _ (norm_smul_inv_norm (𝕜 := 𝕜) hk)
  change ip y (c.r _) = 0 at h
  rw [hz',inner_smul_right,inner_smul_right] at h
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).resolve_left
    (inv_ne_zero (by simp [hk]))

end ProjectiveMomentLifting.Moving
