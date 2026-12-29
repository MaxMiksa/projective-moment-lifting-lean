import ProjectiveMomentLifting.BlockPacking

noncomputable section
namespace ProjectiveMomentLifting.Block
open Module ContinuousLinearMap
open scoped InnerProductSpace Classical
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {H W : Submodule 𝕜 E} {F : E → ℝ}

variable (𝕜) in
/-- Uniform distance on the unit sphere to forms with Hermitian operator.
The inner-product identity expresses self-adjointness without choosing a basis. -/
def distance (F : E → ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ T : E →L[𝕜] E, (∀ x y, ⟪T x,y⟫_𝕜 = ⟪x,T y⟫_𝕜) ∧
    ∀ x : E, ‖x‖ = 1 → |F x - RCLike.re ⟪x,T x⟫_𝕜| ≤ r}

lemma distance_le {r : ℝ} (hr : 0 ≤ r) (T : E →L[𝕜] E)
    (hT : ∀ x : E, ‖x‖ = 1 → |F x - RCLike.re ⟪x,T x⟫_𝕜| ≤ r) :
    distance 𝕜 F ≤ r := by
  letI : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let S := (↑(1/2 : ℝ) : 𝕜) • (T + star T)
  have hs : IsSelfAdjoint S := by
    apply IsSelfAdjoint.smul _ (IsSelfAdjoint.add_star_self T)
    simp [IsSelfAdjoint]
  refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨hr,S,?_,?_⟩
  · intro x y
    simpa only [isSelfAdjoint_iff'.mp hs] using adjoint_inner_right S x y |>.symm
  · intro x hx
    have he : RCLike.re ⟪x,S x⟫_𝕜 = RCLike.re ⟪x,T x⟫_𝕜 := by
      unfold S
      rw [smul_apply,add_apply,star_eq_adjoint,inner_smul_right,
        inner_add_right,adjoint_inner_right,RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,
        map_add,inner_re_symm (T x) x]
      ring
    rw [he]
    exact hT x hx

lemma growth (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : 𝕜) (x : E), F (a • x) = ‖a‖ ^ 2 * F x) :
    ∃ C : ℝ, ∀ x : E, |F x| ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,fun x => ?_⟩
  by_cases hx : x = 0
  · have hz : F 0 = 0 := by simpa using hs 0 0
    simp [hx,hz]
  have hp : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have hh := hs (‖x‖ : 𝕜) ((‖x‖ : 𝕜)⁻¹ • x)
  rw [smul_inv_smul₀ hp,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
  rw [hh,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ (norm_smul_inv_norm (𝕜 := 𝕜) hx)) (sq_nonneg _)

/-- Pull the tail operator back along the contraction. Only the new
three-axis error is charged at the factor twenty. -/
lemma combine {B M : ℝ} (hBM : M ≤ B)
    (T L : E →L[𝕜] E) (hL : ∀ x ∈ H, L x ∈ H ⊓ Wᗮ ∧ ‖L x‖ ≤ ‖x‖ ∧
      |F x - RCLike.re ⟪x,T x⟫_𝕜 - F (L x)| + 2*M * ‖L x‖ ^ 2 ≤ 20 * (2*M) * ‖x‖ ^ 2)
    (U : E →L[𝕜] E) (hU : ∀ y ∈ H ⊓ Wᗮ,
      |F y - RCLike.re ⟪y,U y⟫_𝕜| ≤ (2*M + 40*(B-M)) * ‖y‖ ^ 2) :
    ∃ S : E →L[𝕜] E, ∀ x ∈ H, |F x - RCLike.re ⟪x,S x⟫_𝕜| ≤ 40 * B * ‖x‖ ^ 2 := by
  letI : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  refine ⟨T + (adjoint L).comp (U.comp L),fun x hx => ?_⟩
  obtain ⟨hy,hn,he⟩ := hL x hx
  rw [add_apply,comp_apply,comp_apply,inner_add_right,adjoint_inner_right,map_add,
    ← sub_sub]
  apply (abs_sub_le _ (F (L x)) _).trans
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (show 0 ≤ 40*(B-M) by linarith)
  linarith only [he,hU _ hy,hc]

variable (𝕜) in
/-- Take the infimum only after the entire packing has been processed. -/
theorem distance_le_packingThree (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (h : ∀ B : ℝ, packingThree 𝕜 F ⊤ < B →
      ∃ S : E →L[𝕜] E, ∀ x ∈ (⊤ : Submodule 𝕜 E),
        |F x - RCLike.re ⟪x,S x⟫_𝕜| ≤ 40 * B * ‖x‖ ^ 2) :
    distance 𝕜 F ≤ 40 * packingThree 𝕜 F ⊤ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h0 : 0 ≤ packingThree 𝕜 F ⊤ := packing_le_packingThree hb (.empty _)
  obtain ⟨S,hS⟩ := h (packingThree 𝕜 F ⊤ + ε / 40) (by linarith)
  apply distance_le (by linarith) S
  intro x hx
  have he := hS x Submodule.mem_top
  rw [hx,one_pow,mul_one] at he
  linarith

end ProjectiveMomentLifting.Block
