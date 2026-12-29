import ProjectiveMomentLifting.EqualRays

noncomputable section
namespace ProjectiveMomentLifting.Equal
open Coordinates Anchor Grouped
open Set Filter Topology
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "U" => Coordinates.Unit E
local notation "Z" => (Fin p.d → E)

local notation "ip" => @inner 𝕜 E _

open MeasureTheory Measured

def pairing (z : Z) : Z →L[𝕜] 𝕜 :=
  ∑ i, (innerSL 𝕜 (z i)).comp (ContinuousLinearMap.proj i)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem pairing_apply (z w : Z) : pairing (𝕜 := 𝕜) z w = ∑ i, ip (z i) (w i) := by
  simp [pairing, ContinuousLinearMap.sum_apply]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem pairing_symm (z w : Z) :
    pairing (𝕜 := 𝕜) z w = conj (pairing (𝕜 := 𝕜) w z) := by
  simp only [pairing_apply, map_sum, inner_conj_symm]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem pairing_proj (y : U) (z : Z) :
    pairing (𝕜 := 𝕜) (proj b y) z = ip (vec y) (evaluate b (vec y) z) := by
  simp only [pairing_apply, proj, inner_smul_left, inner_conj_symm, evaluate,
    inner_sum, inner_smul_right, OrthonormalBasis.repr_apply_apply]

theorem pairing_centered (y x : U) :
    pairing (𝕜 := 𝕜) (proj b y) (centered b x) =
      ((Kernels.overlap (feature b) x y : ℝ) : 𝕜) - ((p.d : ℝ)⁻¹ : 𝕜) := by
  rw [centered, map_sub, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul,
    pairing_proj, pairing_proj, evaluate_proj, inner_smul_right, smul_eq_mul,
    show evaluate b (vec y) (fun i => b i) = vec y from b.sum_repr _,
    inner_self_eq_norm_sq_to_K, norm_vec, overlap_eq]
  rw [← inner_conj_symm (vec y) (vec x), mul_comm, RCLike.conj_mul]
  simp [RCLike.ofReal_pow]

def axis (c : OrthonormalBasis (Fin p.d) 𝕜 E) (i : Fin p.d) : U :=
  ⟨c i, c.norm_eq_one i⟩

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem sum_proj (c : OrthonormalBasis (Fin p.d) 𝕜 E) :
    ∑ i, proj b (axis c i) = (fun i => b i) := by
  funext j
  rw [Finset.sum_apply]
  simpa only [OrthonormalBasis.repr_apply_apply] using c.sum_repr (b j)

theorem sum_centered (c : OrthonormalBasis (Fin p.d) 𝕜 E) :
    ∑ i, centered b (axis c i) = 0 := by
  have hd : (p.d : ℝ) ≠ 0 := by exact_mod_cast (by have := dimBound p; omega : p.d ≠ 0)
  unfold centered
  rw [Finset.sum_sub_distrib, sum_proj, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hd,
    one_smul, sub_self]

theorem centered_mean (a : Iso p.d (feature b)) :
    (∫ x, centered b x ∂a.law) = 0 := by
  letI := compact_unit b
  have hint : Integrable (centered b) a.law :=
    (continuous_centered b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let z := ∫ x, centered b x ∂a.law
  have hz (y : U) : pairing (𝕜 := 𝕜) z (proj b y) = 0 := by
    rw [pairing_symm, show z = ∫ x, centered b x ∂a.law from rfl, ← ContinuousLinearMap.integral_comp_comm _ hint]
    simp_rw [pairing_centered]
    have hm : (∫ x, Kernels.overlap (feature b) x y ∂a.law) = (p.d : ℝ)⁻¹ := by
      have hd : (p.d : ℝ) ≠ 0 := by exact_mod_cast (by have := dimBound p; omega : p.d ≠ 0)
      apply mul_left_cancel₀ hd
      rw [a.moment, mul_inv_cancel₀ hd]
    have hi : Integrable (fun x => (Kernels.overlap (feature b) x y : 𝕜)) a.law :=
      (RCLike.ofRealCLM (K := 𝕜)).integrable_comp (overlap_integrable (feature b) y a.law)
    rw [integral_sub hi (integrable_const _), integral_ofReal, hm]
    simp
  have hbase : pairing (𝕜 := 𝕜) z (fun i => b i) = 0 := by
    rw [← sum_proj b b, map_sum]
    exact Finset.sum_eq_zero fun i _ => hz _
  have hzc (x : U) : pairing (𝕜 := 𝕜) z (centered b x) = 0 := by
    rw [centered, map_sub, hz, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      map_smul, hbase, smul_zero, sub_zero]
  have hzz : pairing (𝕜 := 𝕜) z z = 0 := by
    exact ((pairing (𝕜 := 𝕜) z).integral_comp_comm hint).symm.trans (by simp [hzc])
  have hs : ∑ i, ‖z i‖ ^ 2 = 0 := by
    apply RCLike.ofReal_injective (K := 𝕜)
    simpa [pairing_apply, inner_self_eq_norm_sq_to_K] using hzz
  change z = 0
  funext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖z j‖)).mp hs i
    (Finset.mem_univ i)
  simpa using he

end ProjectiveMomentLifting.Equal
