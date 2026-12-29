import ProjectiveMomentLifting.AxisFit
import ProjectiveMomentLifting.AxisConstants
open scoped InnerProductSpace ComplexConjugate
open Module Submodule
namespace ProjectiveMomentLifting.Axis
noncomputable section
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {F : E → ℝ} {H W : Submodule 𝕜 E} {δ : ℝ}

def tail (H : Submodule 𝕜 E) (e : E) := (span 𝕜 {e})ᗮ ⊓ H

def residual (𝕜 : Type) [RCLike 𝕜] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (e : E) : E →L[𝕜] E :=
  ContinuousLinearMap.id 𝕜 E - (innerSL 𝕜 e).smulRight e

omit [FiniteDimensional 𝕜 E] in
theorem split (e x : E) : ⟪e,x⟫_𝕜 • e + residual 𝕜 e x = x :=
  add_sub_cancel _ _

omit [FiniteDimensional 𝕜 E] in
theorem residual_mem {e x : E} (he : ‖e‖ = 1) (heH : e ∈ H) (hx : x ∈ H) :
    residual 𝕜 e x ∈ tail H e := by
  refine ⟨mem_orthogonal_singleton_iff_inner_right.mpr ?_,H.sub_mem hx (H.smul_mem _ heH)⟩
  change ⟪e,x - ⟪e,x⟫_𝕜 • e⟫_𝕜 = 0
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,he]
  simp

omit [FiniteDimensional 𝕜 E] in
theorem tail_orth {e x : E} (h : x ∈ tail H e) : ⟪e,x⟫_𝕜 = 0 :=
  mem_orthogonal_singleton_iff_inner_right.mp h.1

omit [FiniteDimensional 𝕜 E] in
theorem tail_combine {e x : E} (he : ‖e‖ = 1) (hew : e ∈ W)
    (hx : x ∈ tail H e ⊓ (tail W e)ᗮ) : x ∈ H ⊓ Wᗮ := by
  refine ⟨hx.1.2,(W.mem_orthogonal x).mpr ?_⟩
  intro w hw
  have ho := ((tail W e).mem_orthogonal x).mp hx.2 _ (residual_mem he hew hw)
  conv_lhs => lhs; rw [← split (𝕜 := 𝕜) e w]
  rw [inner_add_left,inner_smul_left,tail_orth hx.1,ho,mul_zero,zero_add]

theorem tail_size {e : E} (he : ‖e‖ = 1) (hew : e ∈ W) :
    1 + finrank 𝕜 (tail W e) = finrank 𝕜 W := by
  have h := finrank_add_inf_finrank_orthogonal ((span_singleton_le_iff_mem e W).mpr hew)
  rw [finrank_span_singleton (show e ≠ 0 by intro he0; simp [he0] at he)] at h
  exact h

theorem realize (e : E) (r : ℝ) (Y : Submodule 𝕜 E) (l : Y →ₗ[𝕜] 𝕜) :
    ∃ T : E →L[𝕜] E, ∀ x : E, ∀ y : Y, residual 𝕜 e x = y →
      value T x = ‖⟪e,x⟫_𝕜‖ ^ 2 * r + 2 * RCLike.re (conj ⟪e,x⟫_𝕜 * l y) := by
  let f := l.toContinuousLinearMap.comp (Y.orthogonalProjection.comp (residual 𝕜 e))
  refine ⟨((r : 𝕜) • innerSL 𝕜 e + (2 : 𝕜) • f).smulRight e,fun x y hy => ?_⟩
  have hfy : f x = l y := by
    change l (Y.orthogonalProjection (residual 𝕜 e x)) = _
    rw [hy,orthogonalProjection_mem_subspace_eq_self]
  change RCLike.re ⟪x,((r : 𝕜) * ⟪e,x⟫_𝕜 + 2 * f x) • e⟫_𝕜 = _
  rw [hfy,inner_smul_right,← inner_conj_symm x e]
  have alg (a z : 𝕜) :
      ((r : 𝕜) * a + 2 * z) * conj a =
        (‖a‖ ^ 2 : ℝ) * (r : 𝕜) + (conj a * z + conj a * z) := by
    rw [RCLike.ofReal_pow,← RCLike.conj_mul]
    ring
  rw [alg,map_add,RCLike.re_ofReal_mul,RCLike.ofReal_re,map_add,two_mul]

theorem single {e : E} (he : ‖e‖ = 1) {U : Submodule 𝕜 E}
    (heu : e ∈ U) (hu : U ≤ H) (hH : 3 ≤ finrank 𝕜 H)
    (hd : 0 ≤ δ)
    (hb : ∃ C : ℝ, ∀ x : E, |F x| ≤ C * ‖x‖ ^ 2)
    (hf : ∀ V : Submodule 𝕜 E, V ≤ H → finrank 𝕜 V = 3 →
      ∃ T : E →L[𝕜] E, ∀ x ∈ V, |F x - value T x| ≤ δ * ‖x‖ ^ 2)
    {b c : ℝ} (hc : Transition b c) :
    ∃ T : E →L[𝕜] E, ∀ x ∈ U, residual 𝕜 e x ∈ tail U e ∧
      ‖residual 𝕜 e x‖ ≤ ‖x‖ ∧
      |F x - value T x - F (residual 𝕜 e x)| + b * δ * ‖residual 𝕜 e x‖ ^ 2 ≤
        c * δ * ‖x‖ ^ 2 := by
  obtain ⟨l,hl⟩ := uniform he (hu heu) hH hd hb hf (tail U e)
    (le_trans inf_le_right hu) (fun y => tail_orth y.property)
  obtain ⟨T,hT⟩ := realize e (F e) (tail U e) l
  refine ⟨T,fun x hx => ?_⟩
  let a := ⟪e,x⟫_𝕜
  let y : tail U e := ⟨residual 𝕜 e x,residual_mem he heu hx⟩
  have hxy : a • e + (y : E) = x := split e x
  have hp : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖y‖ ^ 2 := by
    have h := pyth he (tail_orth y.property) a
    rw [hxy] at h
    exact h
  refine ⟨y.property,?_,?_⟩
  · change ‖y‖ ≤ ‖x‖
    nlinarith [sq_nonneg ‖a‖,norm_nonneg x]
  obtain ⟨S,hs,hy,hadd,hm⟩ := hl a y
  have est := hc.estimate hd hadd hs hy hm
  rw [value_add] at est
  rw [hxy] at est
  rw [hT x y rfl,hp]
  change |F x - (‖a‖ ^ 2 * F e + 2 * RCLike.re (conj a * l y)) - F y| +
    b * δ * ‖y‖ ^ 2 ≤ _
  convert est using 3
  ring

end
end ProjectiveMomentLifting.Axis
