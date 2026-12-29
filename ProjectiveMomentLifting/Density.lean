import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology RCLike InnerProductSpace
open scoped ComplexConjugate
noncomputable section
namespace ProjectiveMomentLifting.Density

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]
local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

def q (B : H →L[𝕜] H) (x : H) : ℝ := re ⟪B x, x⟫

def TraceLE (B : H →L[𝕜] H) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (u : Fin n → H), Orthonormal 𝕜 u → ∑ i, q B (u i) ≤ c

def LocalApprox (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    (f : H → ℝ) (ε v : ℝ) : Prop :=
  ∀ s : Finset H, (∀ x ∈ s, ‖x‖ = 1) →
    ∃ B : H →L[𝕜] H, B.IsPositive ∧ TraceLE B (1 + ε) ∧
      ∀ x ∈ s, |f x - q B x| ≤ 2 * v * ε

variable {B : H →L[𝕜] H} {c ε v : ℝ} {f : H → ℝ}

omit [CompleteSpace H] in
lemma TraceLE.unit (h : TraceLE B c) (x : H) (hx : ‖x‖ = 1) : q B x ≤ c := by
  have ho : Orthonormal 𝕜 (fun _ : Fin 1 => x) :=
    ⟨fun _ => hx, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  simpa using h 1 _ ho

lemma symm_inner (hp : B.IsPositive) (x y : H) : ⟪B x, y⟫ = ⟪x, B y⟫ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp.1 x y

lemma TraceLE.bound (h : TraceLE B c) (hp : B.IsPositive) (x : H) :
    ‖B x‖ ≤ c * ‖x‖ := by
  have hu (y : H) (hy : ‖y‖ = 1) : ‖B y‖ ≤ c := by
    by_cases hz : B y = 0
    · rw [hz, norm_zero]
      exact (hp.inner_nonneg_left y).trans (h.unit y hy)
    let z := (‖B y‖ : 𝕜)⁻¹ • B y
    have hz' : ‖z‖ = 1 := norm_smul_inv_norm hz
    have he : re ⟪B y, z⟫ = ‖B y‖ := by
      dsimp [z]
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, sq,
        inv_mul_cancel_left₀ (by simp [hz]), ofReal_re]
    have he' : re ⟪B z, y⟫ = ‖B y‖ := by
      rw [symm_inner hp, inner_re_symm, he]
    have hn := hp.inner_nonneg_left (y - z)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, map_sub, map_sub,
      map_sub, he, he'] at hn
    have ha := h.unit y hy
    have hb := h.unit z hz'
    unfold q at ha hb
    linarith
  by_cases hx : x = 0
  · simp [hx]
  have ha := hu _ (norm_smul_inv_norm (𝕜 := 𝕜) hx)
  rw [map_smul, norm_smul, norm_inv, norm_ofReal,
    abs_norm, inv_mul_eq_div] at ha
  exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp ha

/-- A single ultrafilter controls all matrix coefficients, without separability. -/
theorem wot_limit {ι : Type*} (U : Ultrafilter ι) (A : ι → H →L[𝕜] H)
    (hp : ∀ i, (A i).IsPositive) (ht : ∀ i, TraceLE (A i) c) :
    ∃ T : H →L[𝕜] H, T.IsPositive ∧ TraceLE T c ∧
      ∀ x y, Tendsto (fun i => ⟪A i x, y⟫) (U : Filter ι) (𝓝 ⟪T x, y⟫) := by
  have coeff (x y : H) : ∃ z : 𝕜, ‖z‖ ≤ c * ‖x‖ * ‖y‖ ∧
      Tendsto (fun i => ⟪A i x, y⟫) (U : Filter ι) (𝓝 z) := by
    let g := fun i => ⟪A i x, y⟫
    have hm : Metric.closedBall (0 : 𝕜) (c * ‖x‖ * ‖y‖) ∈ U.map g := by
      change ∀ᶠ i in (U : Filter ι), g i ∈ _
      filter_upwards with i
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((ht i).bound (hp i) x) (norm_nonneg _))
    obtain ⟨z, hz, hl⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Ultrafilter.coe_map] at hl
    exact ⟨z, hz, hl⟩
  choose a ha hl using coeff
  have row (x : H) : ∃ z : H, ∀ y, ⟪z, y⟫ = a x y := by
    let L : H →ₗ[𝕜] 𝕜 :=
      { toFun := a x
        map_add' := fun y z => tendsto_nhds_unique (hl x (y + z))
          (by simpa only [inner_add_right] using (hl x y).add (hl x z))
        map_smul' := fun r y => tendsto_nhds_unique (hl x (r • y))
          (by simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using
            (hl x y).const_mul r) }
    exact ⟨(toDual 𝕜 H).symm (L.mkContinuous (c * ‖x‖) (ha x)),
      fun _ => toDual_symm_apply⟩
  choose t he using row
  have lim (x y : H) : Tendsto (fun i => ⟪A i x, y⟫) (U : Filter ι) (𝓝 ⟪t x, y⟫) :=
    he x y |>.symm ▸ hl x y
  let L : H →ₗ[𝕜] H :=
    { toFun := t
      map_add' := fun x y => ext_inner_right 𝕜 fun z =>
        tendsto_nhds_unique (lim (x + y) z)
          (by simpa only [map_add, inner_add_left] using (lim x z).add (lim y z))
      map_smul' := fun r x => ext_inner_right 𝕜 fun z =>
        tendsto_nhds_unique (lim (r • x) z)
          (by simpa only [map_smul, inner_smul_left, RingHom.id_apply] using
            (lim x z).const_mul (conj r)) }
  have hb (x : H) : ‖L x‖ ≤ c * ‖x‖ := by
    obtain ⟨i, -⟩ := (Eventually.of_forall (f := (U : Filter ι)) fun _ => True.intro).exists
    change ‖t x‖ ≤ _
    by_cases h : t x = 0
    · rw [h, norm_zero]
      exact (norm_nonneg _).trans ((ht i).bound (hp i) x)
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
    have hh := ha x (t x)
    rw [← he, inner_self_eq_norm_sq_to_K, norm_pow, norm_ofReal, abs_norm, sq] at hh
    exact hh
  let T := L.mkContinuous c hb
  have hw (x y : H) : Tendsto (fun i => ⟪A i x, y⟫) (U : Filter ι) (𝓝 ⟪T x, y⟫) :=
    lim x y
  have hq (x : H) : Tendsto (fun i => q (A i) x) (U : Filter ι) (𝓝 (q T x)) :=
    continuous_re.continuousAt.tendsto.comp (hw x x)
  refine ⟨T, ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_, ?_⟩, ?_, hw⟩
  · intro x y
    change ⟪T x, y⟫ = ⟪x, T y⟫
    apply tendsto_nhds_unique (hw x y)
    have hc := (continuous_star.continuousAt.tendsto.comp (hw y x))
    simpa only [Function.comp_def, ← starRingEnd_apply, inner_conj_symm,
      ← symm_inner (hp _)] using hc
  · exact fun x => ge_of_tendsto (hq x) (Eventually.of_forall fun i => (hp i).2 x)
  · intro n u hu
    exact le_of_tendsto (tendsto_finset_sum _ fun j _ => hq (u j))
      (Eventually.of_forall fun i => ht i n u hu)

theorem globalApprox (h : LocalApprox 𝕜 f ε v) :
    ∃ B : H →L[𝕜] H, B.IsPositive ∧ TraceLE B (1 + ε) ∧
      ∀ x, ‖x‖ = 1 → |f x - q B x| ≤ 2 * v * ε := by
  classical
  let s (t : Finset H) := t.filter (fun x => ‖x‖ = 1)
  choose A hp ht ha using fun t => h (s t) (fun _ hx => (Finset.mem_filter.mp hx).2)
  let U := Ultrafilter.of (atTop : Filter (Finset H))
  obtain ⟨B, hb, hc, hw⟩ := wot_limit U A hp ht
  refine ⟨B, hb, hc, fun x hx => ?_⟩
  have hq : Tendsto (fun t => q (A t) x) (U : Filter (Finset H)) (𝓝 (q B x)) :=
    continuous_re.continuousAt.tendsto.comp (hw x x)
  apply le_of_tendsto (tendsto_const_nhds.sub hq |>.abs)
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({x} : Finset H)] with t ht'
  exact ha t x (Finset.mem_filter.mpr ⟨ht' (Finset.mem_singleton_self _), hx⟩)

/-- The trace of a positive operator is the least upper bound of finite diagonals. -/
def HasTrace (B : H →L[𝕜] H) (t : ℝ) : Prop :=
  TraceLE B t ∧ ∀ c, TraceLE B c → t ≤ c

def NormalDensity (B : H →L[𝕜] H) : Prop := B.IsPositive ∧ HasTrace B 1

omit [CompleteSpace H] in
lemma q_add (A B : H →L[𝕜] H) (x : H) : q (A + B) x = q A x + q B x := by
  simp [q, inner_add_left]

omit [CompleteSpace H] in
lemma q_scale (B : H →L[𝕜] H) (r : ℝ) (x : H) :
    q ((r : 𝕜) • B) x = r * q B x := by
  simp [q, inner_smul_left, re_ofReal_mul]

lemma positive_scale (hp : B.IsPositive) {r : ℝ} (hr : 0 ≤ r) :
    ((r : 𝕜) • B).IsPositive := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_, fun x => ?_⟩
  · intro x y
    change ⟪(r : 𝕜) • B x, y⟫ = ⟪x, (r : 𝕜) • B y⟫
    rw [inner_smul_left, inner_smul_right, conj_ofReal, symm_inner hp]
  · change 0 ≤ q _ x
    rw [q_scale]
    exact mul_nonneg hr (hp.2 x)

def proj {n : ℕ} (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    (u : Fin n → H) : H →L[𝕜] H :=
  ∑ i, (innerSL 𝕜 (u i)).smulRight (u i)

omit [CompleteSpace H] in
lemma q_proj {n : ℕ} (u : Fin n → H) (x : H) :
    q (proj 𝕜 u) x = ∑ i, ‖⟪u i, x⟫‖ ^ 2 := by
  simp only [q, proj, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply, sum_inner, inner_smul_left, RCLike.conj_mul, ← ofReal_pow,
    map_sum, ofReal_re]

lemma positive_proj {n : ℕ} (u : Fin n → H) : (proj 𝕜 u).IsPositive := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_, fun x => ?_⟩
  · intro x y
    change ⟪proj 𝕜 u x, y⟫ = ⟪x, proj 𝕜 u y⟫
    simp only [proj, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      inner_conj_symm, mul_comm]
  · change 0 ≤ q (proj 𝕜 u) x
    rw [q_proj]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace H] in
lemma trace_proj {n : ℕ} {u : Fin n → H} (hu : Orthonormal 𝕜 u) :
    HasTrace (proj 𝕜 u) n := by
  constructor
  · intro m w hw
    simp only [q_proj]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [norm_inner_symm (u i), hu.1 i, one_pow] using
          (hw.sum_inner_products_le (s := Finset.univ) (u i))
      _ = n := by simp
  · intro c hc
    simpa [q_proj, orthonormal_iff_ite.mp hu, apply_ite (fun z : 𝕜 => ‖z‖), ite_pow] using hc n u hu

omit [CompleteSpace H] in
lemma large_frame (hi : ¬ FiniteDimensional 𝕜 H) (n : ℕ) :
    ∃ u : Fin n → H, Orthonormal 𝕜 u := by
  obtain ⟨s, -, hs, hm⟩ := exists_maximal_orthonormal (orthonormal_empty 𝕜 H)
  haveI : Infinite s := by
    apply not_finite_iff_infinite.mp
    intro hf
    haveI := FiniteDimensional.span_of_finite 𝕜 (Set.finite_coe_iff.mp hf)
    have htop := Submodule.orthogonal_eq_bot_iff.mp
      ((maximal_orthonormal_iff_orthogonalComplement_eq_bot hs).mp hm)
    apply hi
    exact FiniteDimensional.of_surjective (Submodule.span 𝕜 s).subtype
      (fun x => ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩)
  exact ⟨_, hs.comp (fun i : Fin n => Infinite.natEmbedding s i)
    ((Infinite.natEmbedding s).injective.comp Fin.val_injective)⟩

/-- Saturate the trace constraint by moving along a finite rank projection. -/
lemma fill (hi : ¬ FiniteDimensional 𝕜 H) (he : 0 < ε)
    (hp : B.IsPositive) (ht : TraceLE B 1) :
    ∃ T : H →L[𝕜] H, NormalDensity T ∧ ∀ x, ‖x‖ = 1 → |q B x - q T x| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnε := (div_lt_iff₀ he).mp hn
  obtain ⟨u, hu⟩ := large_frame hi n
  let P := proj 𝕜 u
  have hP : HasTrace P n := trace_proj hu
  let T (r : ℝ) := B + (r : 𝕜) • P
  have eqs (r : ℝ) (m : ℕ) (w : Fin m → H) :
      ∑ i, q (T r) (w i) = ∑ i, q B (w i) + r * ∑ i, q P (w i) := by
    simp only [T, q_add, q_scale, Finset.sum_add_distrib, Finset.mul_sum]
  let S := {r : ℝ | TraceLE (T r) 1}
  have hz : 0 ∈ S := by simpa [S, T] using ht
  have bound : ∀ r ∈ S, r ≤ ε := by
    intro r hr
    by_contra! h
    have hr' := lt_trans he h
    have hc : TraceLE P (1 / r) := by
      intro m w hw
      have h1 := hr m w hw
      rw [eqs] at h1
      have h2 : 0 ≤ ∑ i, q B (w i) := Finset.sum_nonneg fun i _ => hp.2 _
      rw [le_div_iff₀ hr', mul_comm]
      linarith
    have h3 := (le_div_iff₀ hr').mp (hP.2 _ hc)
    exact (hnε.trans (mul_lt_mul_of_pos_left h hn')).not_le h3
  have hbd : BddAbove S := ⟨ε, bound⟩
  let r := sSup S
  have hr : 0 ≤ r := le_csSup hbd hz
  have hrε : r ≤ ε := csSup_le ⟨0, hz⟩ bound
  have htr : TraceLE (T r) 1 := by
    intro m w hw
    rw [eqs]
    have hcl : IsClosed {a : ℝ | ∑ i, q B (w i) + a * ∑ i, q P (w i) ≤ 1} :=
      isClosed_le (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
    apply closure_minimal (s := S) _ hcl (csSup_mem_closure ⟨0, hz⟩ hbd)
    intro a ha
    simpa only [Set.mem_setOf_eq, ← eqs] using ha m w hw
  refine ⟨T r, ⟨hp.add (positive_scale (positive_proj u) hr), htr, ?_⟩, ?_⟩
  · intro c hc
    apply le_of_not_gt
    intro h
    let d := (1 - c) / (n : ℝ)
    have hd : 0 < d := div_pos (sub_pos.mpr h) hn'
    have hm : r + d ∈ S := by
      intro m w hw
      rw [eqs, add_mul, ← add_assoc, ← eqs]
      have h1 := mul_le_mul_of_nonneg_left (hP.1 m w hw) hd.le
      have h2 : d * n = 1 - c := div_mul_cancel₀ _ hn'.ne'
      linarith [hc m w hw]
    exact (lt_add_of_pos_right r hd).not_le (le_csSup hbd hm)
  · intro x hx
    unfold T
    rw [q_add, q_scale, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (mul_nonneg hr (show 0 ≤ q P x from (positive_proj u).2 x))]
    have hpx : q P x ≤ 1 := by
      rw [show P = proj 𝕜 u from rfl, q_proj]
      simpa [hx] using hu.sum_inner_products_le (s := Finset.univ) x
    exact (mul_le_of_le_one_right hr hpx).trans hrε

/-- Above unit trace, divide by the actual least upper bound. -/
lemma shrink (hp : B.IsPositive) (ht : TraceLE B (1 + ε)) (ho : ¬ TraceLE B 1) :
    ∃ T : H →L[𝕜] H, NormalDensity T ∧ ∀ x, ‖x‖ = 1 → |q B x - q T x| ≤ ε := by
  let S := {c : ℝ | TraceLE B c}
  have hn : S.Nonempty := ⟨_, ht⟩
  have hl : 1 ∈ lowerBounds S := by
    intro c hc
    exact le_of_not_gt fun h => ho fun n u hu => (hc n u hu).trans h.le
  let t := sInf S
  have h1 : 1 ≤ t := le_csInf hn hl
  have h2 : t ≤ 1 + ε := csInf_le ⟨1, hl⟩ (show 1 + ε ∈ S from ht)
  have h3 : TraceLE B t := fun n u hu => le_csInf hn fun _ hc => hc n u hu
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one h1
  refine ⟨((t⁻¹ : ℝ) : 𝕜) • B, ⟨positive_scale hp (inv_pos.mpr ht0).le, ?_, ?_⟩, ?_⟩
  · intro n u hu
    simp only [q_scale, inv_mul_eq_div, ← Finset.sum_div]
    exact (div_le_one ht0).mpr (h3 n u hu)
  · intro c hc
    have h : c * t ∈ S := by
      intro n u hu
      have ha := hc n u hu
      simp only [q_scale, inv_mul_eq_div, ← Finset.sum_div] at ha
      exact (div_le_iff₀ ht0).mp ha
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact csInf_le ⟨1, hl⟩ h) ht0
  · intro x hx
    rw [q_scale, ← one_sub_mul]
    have ha := sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
    rw [abs_of_nonneg (mul_nonneg ha (show 0 ≤ q B x from hp.2 x))]
    apply (mul_le_mul_of_nonneg_left (h3.unit x hx) ha).trans
    rw [sub_mul, one_mul, inv_mul_cancel₀ ht0.ne']
    linarith

/-- Lower mass is needed only at zero error. -/
def FullMass (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (f : H → ℝ) : Prop :=
  ∀ c : ℝ, (∀ (n : ℕ) (u : Fin n → H), Orthonormal 𝕜 u → ∑ i, f (u i) ≤ c) → 1 ≤ c

omit [CompleteSpace H] in
lemma fullMass_of_hasSum {ι : Type*} {u : ι → H} (hu : Orthonormal 𝕜 u)
    (hs : HasSum (fun i => f (u i)) 1) : FullMass 𝕜 f := by
  intro c hc
  apply le_of_tendsto hs
  filter_upwards with s
  let e := (Fintype.equivFin s).symm
  have h := hc _ _ (hu.comp (fun i => (e i).val) (Subtype.val_injective.comp e.injective))
  change ∑ i, f (u (e i).val) ≤ c at h
  rw [← Finset.sum_attach s (fun i => f (u i))]
  exact (e.sum_comp (fun j : s => f (u j.val))).symm.le.trans h

theorem density (hi : ¬ FiniteDimensional 𝕜 H) (he : 0 ≤ ε)
    (hz : ε = 0 → FullMass 𝕜 f) (h : LocalApprox 𝕜 f ε v) :
    ∃ T : H →L[𝕜] H, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ (2 * v + 1) * ε := by
  obtain ⟨B, hp, ht, ha⟩ := globalApprox h
  rcases he.eq_or_lt with he0 | he'
  · subst ε
    simp only [add_zero, mul_zero] at ht ha ⊢
    refine ⟨B, ⟨hp, ht, ?_⟩, ha⟩
    intro c hc
    apply hz rfl c
    intro n u hu
    have hq (i : Fin n) : f (u i) = q B (u i) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (ha _ (hu.1 i)))
    simp_rw [hq]
    exact hc n u hu
  have repair : ∃ T : H →L[𝕜] H, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |q B x - q T x| ≤ ε := by
    by_cases hb : TraceLE B 1
    · exact fill hi he' hp hb
    · exact shrink hp ht hb
  obtain ⟨T, hd, hb⟩ := repair
  refine ⟨T, hd, fun x hx => ?_⟩
  rw [add_mul, one_mul]
  exact (abs_sub_le (f x) (q B x) (q T x)).trans (add_le_add (ha x hx) (hb x hx))

theorem real_seven {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} (hi : ¬ FiniteDimensional ℝ E) (he : 0 ≤ ε)
    (hz : ε = 0 → FullMass ℝ g) (h : LocalApprox ℝ g ε 3) :
    ∃ T : E →L[ℝ] E, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |g x - q T x| ≤ 7 * ε := by
  simpa only [show (2 : ℝ) * 3 + 1 = 7 by ring] using density hi he hz h

theorem complex_nine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {g : E → ℝ} (hi : ¬ FiniteDimensional ℂ E) (he : 0 ≤ ε)
    (hz : ε = 0 → FullMass ℂ g) (h : LocalApprox ℂ g ε 4) :
    ∃ T : E →L[ℂ] E, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |g x - q T x| ≤ 9 * ε := by
  simpa only [show (2 : ℝ) * 4 + 1 = 9 by ring] using density hi he hz h

end ProjectiveMomentLifting.Density
