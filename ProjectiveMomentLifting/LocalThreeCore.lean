import ProjectiveMomentLifting.OrbitLaw

/-! Coordinate transfer and extension of three-dimensional fits. -/
noncomputable section
namespace ProjectiveMomentLifting.LocalThree

open scoped InnerProductSpace ComplexConjugate
open Quotient OrbitLaw

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {F : E → ℝ} {V H : Submodule 𝕜 E} {M : ℝ}

/-- The coordinate estimate is used only at dimension three. -/
def CoordinateFit (K : Type*) [RCLike K] : Prop :=
  ∀ {f : Vec K 3 → ℝ} {r : ℝ}, Finite.BorelRay f → r ∈ Radii f → 4 * r ∈ Errors f

private theorem basis_of_rows [FiniteDimensional 𝕜 E]
    (hd : Module.finrank 𝕜 E = 3) (b : OrthonormalBasis (Fin 3) 𝕜 E)
    {U : Square 𝕜 3} (hu : Quotient.Basis U) :
    ∃ c : OrthonormalBasis (Fin 3) 𝕜 E, ∀ i, c i = realize b (U i) := by
  let u := fun i => realize b (U i)
  have ho : Orthonormal 𝕜 u := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [← b.sum_inner_mul_inner]
    have he (k l : Fin 3) : ⟪b l, u k⟫_𝕜 = U k l :=
      congrFun (coords_realize b (U k)) l
    have he' (l : Fin 3) : ⟪u i, b l⟫_𝕜 = conj (U i l) := by
      rw [← he, inner_conj_symm]
    simp_rw [he', he, mul_comm (conj _)]
    simpa [eq_comm] using hu.2 j i
  have hs : Orthonormal 𝕜 (Set.univ.restrict u) := ho.comp _ Subtype.val_injective
  obtain ⟨c,hc⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simpa using hd)
  exact ⟨c, fun i => hc i (Set.mem_univ i)⟩

/-- No attainment of the highest basis sum is required. -/
private theorem centered {ι : Type*} [Nonempty ι] (g : ι → ℝ)
    (hw : ∀ i j, g i - g j ≤ M) :
    ∃ a : ℝ, ∀ i, |g i - a| ≤ M / 2 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have bound (i) : ∀ k, g k ≤ M + g i := fun k => sub_le_iff_le_add.mp (hw k i)
  refine ⟨(⨆ k, g k) - M / 2, fun i => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [ciSup_le (bound i)]
  · have h : BddAbove (Set.range g) := ⟨M + g j, Set.forall_mem_range.mpr (bound j)⟩
    linarith [le_ciSup h i]

private theorem ray (b : OrthonormalBasis (Fin 3) 𝕜 V)
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : 𝕜) (x : E), F (a • x) = ‖a‖ ^ 2 * F x) :
    Finite.BorelRay (fun x : Vec 𝕜 3 => F ((realize b x : V) : E)) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨?_, ⟨C, fun x hx => hC _ (realize_unit b hx)⟩, ?_⟩
  · have hc : Continuous (fun x => ((realize b x : V) : E)) := by
      apply continuous_subtype_val.comp
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
    exact hm.comp hc.borel_measurable
  · intro x _ w hw
    have he : realize b (fun i => w * x i) = w • realize b x := by
      simp [realize, Finset.smul_sum, mul_smul]
    simpa only [he, Submodule.coe_smul_of_tower, hs, hw, one_pow, one_mul]

/-- A matrix acts on the ambient space through the three basis coefficients. -/
private def liftMatrix (b : OrthonormalBasis (Fin 3) 𝕜 V) (A : Square 𝕜 3) :
    E →L[𝕜] E :=
  ∑ i, ∑ j, (innerSL 𝕜 (b j : E)).smulRight (A i j • (b i : E))

private theorem lift_eval (b : OrthonormalBasis (Fin 3) 𝕜 V) (A : Square 𝕜 3)
    (x : V) : RCLike.re ⟪(x : E), liftMatrix b A x⟫_𝕜 = Q A (coords b x) := by
  have h (y z : E) : innerSL 𝕜 y z = ⟪y,z⟫_𝕜 := rfl
  unfold liftMatrix Q coords
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    h, inner_sum, inner_smul_right, Submodule.coe_inner, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_conj_symm]
  ring

theorem extend_unit {T : E →L[𝕜] E} {δ : ℝ}
    (hs : ∀ (a : 𝕜) (x : E), F (a • x) = ‖a‖ ^ 2 * F x)
    (hu : ∀ x ∈ V, ‖x‖ = 1 → |F x - RCLike.re ⟪x,T x⟫_𝕜| ≤ δ) :
    ∀ x ∈ V, |F x - RCLike.re ⟪x,T x⟫_𝕜| ≤ δ * ‖x‖ ^ 2 := by
  intro x hx
  by_cases h : x = 0
  · have hz : F 0 = 0 := by simpa using hs 0 0
    simp [h, hz]
  let a : 𝕜 := (‖x‖ : 𝕜)
  have ha : ‖a‖ = ‖x‖ := by simp [a, RCLike.norm_ofReal]
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact norm_ne_zero_iff.mpr h)
  let y := a⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul, norm_inv, ha, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have he : a • y = x := smul_inv_smul₀ hn x
  have hq : RCLike.re ⟪x,T x⟫_𝕜 = ‖x‖ ^ 2 * RCLike.re ⟪y,T y⟫_𝕜 := by
    conv_lhs => rw [← he, map_smul, inner_smul_left, inner_smul_right,
      ← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, ha]
  have hf : F x = ‖x‖ ^ 2 * F y := by rw [← ha, ← hs, he]
  rw [hf, hq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hu y (V.smul_mem _ hx) hy) (sq_nonneg _)

/-- The width on bases loses a factor of two, not four. -/
theorem fit (hK : CoordinateFit 𝕜) (hd : Module.finrank 𝕜 V = 3) [FiniteDimensional 𝕜 V]
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : 𝕜) (x : E), F (a • x) = ‖a‖ ^ 2 * F x)
    (hw : ∀ b c : OrthonormalBasis (Fin 3) 𝕜 V,
      (∑ i, F (b i : E)) - (∑ i, F (c i : E)) ≤ M) :
    ∃ T : E →L[𝕜] E, ∀ x ∈ V, |F x - RCLike.re ⟪x,T x⟫_𝕜| ≤ 2 * M * ‖x‖ ^ 2 := by
  let b := (stdOrthonormalBasis 𝕜 V).reindex (finCongr hd)
  letI : Nonempty (OrthonormalBasis (Fin 3) 𝕜 V) := ⟨b⟩
  obtain ⟨a, ha⟩ := centered (fun c : OrthonormalBasis (Fin 3) 𝕜 V =>
    ∑ i, F (c i : E)) hw
  let f : Vec 𝕜 3 → ℝ := fun z => F ((realize b z : V) : E)
  have hr : M / 2 ∈ Radii f := by
    refine ⟨a, fun U hu => ?_⟩
    obtain ⟨c,hc⟩ := basis_of_rows hd b hu
    simpa only [f, hc] using ha c
  obtain ⟨A, _, hA⟩ := hK (ray b hm hb hs) hr
  refine ⟨liftMatrix b A, extend_unit hs ?_⟩
  intro x hx hn
  let y : V := ⟨x,hx⟩
  have hy : ‖y‖ = 1 := hn
  have hu : UnitVec (coords b y) := by
    unfold UnitVec coords
    rw [b.sum_sq_norm_inner, hy, one_pow]
  have he : realize b (coords b y) = y := by
    simpa only [realize, coords, b.repr_apply_apply] using b.sum_repr y
  change |F (y : E) - RCLike.re ⟪(y : E), liftMatrix b A y⟫_𝕜| ≤ _
  rw [lift_eval]
  simpa only [f, he, show 4 * (M / 2) = 2 * M by ring] using hA _ hu

/-- Fill the missing directions inside the same parent space. -/
theorem enlarge [FiniteDimensional 𝕜 H] (hv : V ≤ H) {n : ℕ}
    (hd : Module.finrank 𝕜 V ≤ n) (hh : n ≤ Module.finrank 𝕜 H) :
    ∃ W : Submodule 𝕜 E, V ≤ W ∧ W ≤ H ∧ Module.finrank 𝕜 W = n := by
  induction n, hd using Nat.le_induction with
  | base => exact ⟨V, le_rfl, hv, rfl⟩
  | succ n _ ih =>
    obtain ⟨W, hw, hW, he⟩ := ih (by omega)
    haveI := Submodule.finiteDimensional_of_le hW
    have hnot : ¬ H ≤ W := fun h => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (H : Set E) ⊆ W from hnot)
    have hn : x ≠ 0 := fun h => hx' (h.symm ▸ W.zero_mem)
    let L := Submodule.span 𝕜 {x}
    have hl : L ≤ H := (Submodule.span_singleton_le_iff_mem x H).mpr hx
    have hdj : Disjoint W L := Submodule.disjoint_span_singleton.mpr
      (fun h => False.elim (hx' h))
    refine ⟨W ⊔ L, hw.trans le_sup_left, sup_le hW hl, ?_⟩
    have h := W.finrank_sup_add_finrank_inf_eq L
    rw [hdj.eq_bot, finrank_bot, add_zero, he, show Module.finrank 𝕜 L = 1 from
      finrank_span_singleton hn] at h
    exact h

theorem fit_le (hK : CoordinateFit 𝕜) [FiniteDimensional 𝕜 H]
    (hH : 3 ≤ Module.finrank 𝕜 H) (hv : V ≤ H) (hd : Module.finrank 𝕜 V ≤ 3)
    (hm : @Measurable _ _ (borel E) _ F)
    (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (hs : ∀ (a : 𝕜) (x : E), F (a • x) = ‖a‖ ^ 2 * F x)
    (hw : ∀ W : Submodule 𝕜 E, W ≤ H → Module.finrank 𝕜 W = 3 →
      ∀ b c : OrthonormalBasis (Fin 3) 𝕜 W,
        (∑ i, F (b i : E)) - (∑ i, F (c i : E)) ≤ M) :
    ∃ T : E →L[𝕜] E, ∀ x ∈ V, |F x - RCLike.re ⟪x,T x⟫_𝕜| ≤ 2 * M * ‖x‖ ^ 2 := by
  obtain ⟨W, hwV, hwH, he⟩ := enlarge hv hd hH
  haveI := Submodule.finiteDimensional_of_le hwH
  obtain ⟨T,hT⟩ := fit hK he hm hb hs (hw W hwH he)
  exact ⟨T, fun x hx => hT x (hwV hx)⟩

end ProjectiveMomentLifting.LocalThree
