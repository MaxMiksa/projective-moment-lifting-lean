import ProjectiveMomentLifting.AxisGeometry
import ProjectiveMomentLifting.AxisPolar
open scoped InnerProductSpace ComplexConjugate
open Module Submodule
namespace ProjectiveMomentLifting.Axis
noncomputable section
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {F : E → ℝ} {H W : Submodule 𝕜 E} {δ : ℝ}

omit [FiniteDimensional 𝕜 E] in
theorem sample_fit {e : E} (he : ‖e‖ = 1)
    {Y V : Submodule 𝕜 E} [InnerProductSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (ho : ∀ y : Y, ⟪e,(y : E)⟫_𝕜 = 0)
    (hd : 0 ≤ δ) (T : E →L[𝕜] E)
    (ht : ∀ x ∈ V, |F x - value T x| ≤ δ * ‖x‖ ^ 2) (hev : e ∈ V)
    (v : Y) (hv : (v : E) ∈ V) :
    Budget.Fit (fun y : Y => F (e + y)) δ v (mixed T e v) := by
  let u : Y := ‖v‖⁻¹ • v
  have hu : (u : E) ∈ V := by
    unfold u
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact V.smul_mem _ hv
  have hn : ‖u‖ ≤ 1 := by
    by_cases h : v = 0
    · simp [u,h]
    · unfold u
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have aux (w : Y) (hw : (w : E) ∈ V) (hw' : ‖w‖ ≤ 1) :
      |F (e + w) - value T (e + w)| ≤ 2 * δ := by
    apply (ht _ (V.add_mem hev hw)).trans
    have hp := pyth he (ho w) (1 : 𝕜)
    simp only [one_smul,norm_one,one_pow,Submodule.coe_norm] at hp
    rw [hp,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by change 1 + ‖w‖ ^ 2 ≤ 2; nlinarith [norm_nonneg w]) hd
  refine ⟨value T (e + u),value T (e + -(u : E)),aux u hu hn,
    aux (-u) (V.neg_mem hu) (by simpa using hn),?_⟩
  rw [value_diff]
  by_cases h : v = 0
  · simp [h,mixed]
  · unfold u
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Submodule.coe_smul_of_tower, mixed_scale]
    have hn' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [mul_left_comm ‖v‖, ← mul_assoc ‖v‖, mul_inv_cancel₀ hn',one_mul]

theorem uniform {e : E} (he : ‖e‖ = 1) (heH : e ∈ H)
    (hH : 3 ≤ finrank 𝕜 H) (hd : 0 ≤ δ)
    (hb : ∃ C : ℝ, ∀ x : E, |F x| ≤ C * ‖x‖ ^ 2)
    (hf : ∀ V : Submodule 𝕜 E, V ≤ H → finrank 𝕜 V = 3 →
      ∃ T : E →L[𝕜] E, ∀ x ∈ V, |F x - value T x| ≤ δ * ‖x‖ ^ 2)
    (Y : Submodule 𝕜 E) (hy : Y ≤ H) (ho : ∀ y : Y, ⟪e,(y : E)⟫_𝕜 = 0) :
    ∃ l : Y →ₗ[𝕜] 𝕜, ∀ (a : 𝕜) (y : Y),
      ∃ T : E →L[𝕜] E,
        |F e - value T e| ≤ δ ∧
        |F y - value T y| ≤ δ * ‖y‖ ^ 2 ∧
        |F (a • e + y) - value T (a • e + y)| ≤ δ * (‖a‖ ^ 2 + ‖y‖ ^ 2) ∧
        |mixed T e (conj a • (y : E)) - RCLike.re (conj a * l y)| ≤
          Budget.cross * δ * (‖a‖ * ‖y‖) := by
  letI : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal 𝕜 Y
  letI : IsScalarTower ℝ 𝕜 Y := IsScalarTower.of_compHom ℝ 𝕜 Y
  let D (v : Y) := F (e + v)
  obtain ⟨C,hC⟩ := hb
  have hc : 0 ≤ C := by
    have := hC e
    rw [he,one_pow,mul_one] at this
    exact (abs_nonneg _).trans this
  have bound (v : Y) (hv : ‖v‖ ≤ 1) : |D v| ≤ 2 * C := by
    apply (hC (e + v)).trans
    have hp := pyth he (ho v) (1 : 𝕜)
    simp only [one_smul,norm_one,one_pow,Submodule.coe_norm] at hp
    rw [hp,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by change 1 + ‖v‖ ^ 2 ≤ 2; nlinarith [norm_nonneg v]) hc
  have fits (y z : Y) : ∃ b : Y →ₗ[ℝ] ℝ, ∀ v : Y, v = y ∨ v = z ∨ v = y + z →
      Budget.Fit D δ v (b v) := by
    obtain ⟨V,hv,hv3,hev,hyv,hzv⟩ := triple hH heH (hy y.property) (hy z.property)
    obtain ⟨T,ht⟩ := hf V hv hv3
    refine ⟨mixedLinear T e Y,fun v h => sample_fit he ho hd T ht hev v ?_⟩
    rcases h with rfl | rfl | rfl
    · exact hyv
    · exact hzv
    · exact V.add_mem hyv hzv
  obtain ⟨l,hl⟩ := Budget.uniform_axis (𝕜 := 𝕜) hc hd bound fits
  refine ⟨l,fun a y => ?_⟩
  obtain ⟨V,hv,hv3,hev,hyv,_⟩ := triple hH heH (hy y.property) heH
  obtain ⟨T,ht⟩ := hf V hv hv3
  refine ⟨T,by simpa [he] using ht e hev,ht _ hyv,?_,?_⟩
  · simpa only [pyth he (ho y),Submodule.coe_norm] using
      ht _ (V.add_mem (V.smul_mem a hev) hyv)
  · have h := hl (conj a) y _ (sample_fit he ho hd T ht hev (conj a • y)
      (V.smul_mem _ hyv))
    simpa using h

end
end ProjectiveMomentLifting.Axis
