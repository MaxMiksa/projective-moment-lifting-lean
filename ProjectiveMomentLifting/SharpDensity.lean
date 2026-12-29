import ProjectiveMomentLifting.Peaks
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# The uniform normal density coefficient

The tail rotation acts on a whole basis at once. The first limit passes
from finite dilations to all projected lists; the second subdivides columns
while allowing a specified unit column to remain unchanged.

Instead of taking a supporting hyperplane of a concave roof, we separate
a compact set of simultaneous quadratic readings from an upper orthant.
Its nonnegative separator would give a subresolution exceeding the budget.
This uses only the upper estimate for general resolutions. The lower
estimate is needed just for bases and bases with one unchanged column.

The main results are `optimal`, `strict_upper` and `sequence_optimal`.
-/

noncomputable section
namespace ProjectiveMomentLifting.SharpDensity

open scoped InnerProductSpace Classical Topology
open Filter Density Restriction Positive SequenceSpace MeasureTheory

variable {𝕜 E H ι : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {ε U : ℝ}

section Dual
variable [CompleteSpace H]

variable (𝕜) in
def readings (x : ι → H) (U : ℝ) : Set (ι → ℝ) :=
  {y | ∃ T : H →L[𝕜] H, T.IsPositive ∧ TraceLE T U ∧ ∀ i, q T (x i) = y i}

lemma zero_reading (x : ι → H) (hU : 0 ≤ U) : 0 ∈ readings 𝕜 x U :=
  ⟨0, by simpa [proj] using (positive_proj (𝕜 := 𝕜) (fun _ : Fin 0 => (0 : H))), fun _ _ _ => by simpa [q] using hU,
    fun _ => by simp [q]⟩

lemma compact_readings (x : ι → H) (hU : 0 ≤ U) : IsCompact (readings 𝕜 x U) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F hF
  have h (y : ι → ℝ) : ∃ T : H →L[𝕜] H, T.IsPositive ∧ TraceLE T U ∧
      (y ∈ readings 𝕜 x U → ∀ i, q T (x i) = y i) := by
    by_cases hy : y ∈ readings 𝕜 x U
    · obtain ⟨T, hp, ht, h⟩ := hy
      exact ⟨T, hp, ht, fun _ => h⟩
    obtain ⟨T, hp, ht, -⟩ := zero_reading (𝕜 := 𝕜) x hU
    exact ⟨T, hp, ht, fun h => (hy h).elim⟩
  choose A hp ht ha using h
  obtain ⟨T, hT, htr, hl⟩ := wot_limit F A hp ht
  refine ⟨fun i => q T (x i), ⟨T, hT, htr, fun _ => rfl⟩, ?_⟩
  change Tendsto id (F : Filter (ι → ℝ)) (𝓝 _)
  apply tendsto_pi_nhds.mpr
  intro i
  have hq : Tendsto (fun y => q (A y) (x i)) (F : Filter (ι → ℝ)) (𝓝 (q T (x i))) :=
    RCLike.continuous_re.continuousAt.tendsto.comp (hl (x i) (x i))
  exact hq.congr' (Eventually.mono (le_principal_iff.mp hF) fun y hy => ha y hy i)

lemma convex_readings (x : ι → H) : Convex ℝ (readings 𝕜 x U) := by
  rintro y ⟨T, hp, ht, he⟩ z ⟨S, hp', ht', he'⟩ a b ha hb hab
  refine ⟨(a : 𝕜) • T + (b : 𝕜) • S, (positive_scale hp ha).add (positive_scale hp' hb), ?_, ?_⟩
  · intro n w hw
    simp only [q_add, q_scale, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ht n w hw) ha)
      (mul_le_mul_of_nonneg_left (ht' n w hw) hb)).trans (by rw [← add_mul, hab, one_mul])
  · intro i
    simp [q_add, q_scale, he, he']

variable [Fintype ι]

/-- Normalize the nonnegative separating prices at the trace ceiling. -/
lemma separate (x : ι → H) (hU : 0 < U) (g : ι → ℝ)
    (h : Disjoint (readings 𝕜 x U) (Set.Ici g)) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ U < ∑ i, p i * g i ∧
      ∀ y ∈ readings 𝕜 x U, ∑ i, p i * y i ≤ U := by
  obtain ⟨L, a, b, hL, hab, hb⟩ := geometric_hahn_banach_compact_closed
    (convex_readings x) (compact_readings x hU.le) (convex_Ici g) isClosed_Ici h
  have ha : 0 < a := by simpa using hL 0 (zero_reading x hU.le)
  let e := fun i : ι => (Pi.single i (1 : ℝ) : ι → ℝ)
  have hp (i : ι) : 0 ≤ L (e i) := by
    by_contra! hn
    let r := (L g - b) / (-L (e i))
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (hb g (Set.mem_Ici.mpr le_rfl)).le) (by linarith)
    have he : 0 ≤ e i := by
      intro j
      simp [e, Pi.single_apply]
      split <;> norm_num
    have hh := hb (g + r • e i) (Set.mem_Ici.mpr (le_add_of_nonneg_right (smul_nonneg hr he)))
    rw [map_add, map_smul, smul_eq_mul] at hh
    have hr' : r * (-L (e i)) = L g - b := div_mul_cancel₀ _ (by linarith)
    linarith
  have he (y : ι → ℝ) : ∑ i, (U / a * L (e i)) * y i = U / a * L y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← hy, map_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
  refine ⟨fun i => U / a * L (e i), fun i => mul_nonneg (by positivity) (hp i), ?_, ?_⟩
  · rw [he, div_mul_eq_mul_div, lt_div_iff₀ ha]
    exact mul_lt_mul_of_pos_left (hab.trans (hb g (Set.mem_Ici.mpr le_rfl))) hU
  · intro y hy
    rw [he, div_mul_eq_mul_div, div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left (hL y hy).le hU.le

end Dual

variable (𝕜) in
def resolution [Fintype ι] (x : ι → E) (p : ι → ℝ) :=
  ∀ y : E, ∑ i, p i * ‖⟪x i, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2

variable (𝕜) in
def budget (g : E → ℝ) (U : ℝ) :=
  ∀ (ι : Type) [Fintype ι] (x : ι → E) (p : ι → ℝ), (∀ i, ‖x i‖ = 1) →
    (∀ i, 0 ≤ p i) → resolution 𝕜 x p → ∑ i, p i * g (x i) ≤ U

/-- The positive spectral remainder completes an inequality to a resolution. -/
lemma subbudget [FiniteDimensional 𝕜 E] {g : E → ℝ}
    (hg : ∀ x, ‖x‖ = 1 → 0 ≤ g x) (hb : budget 𝕜 g U)
    [Fintype ι] (x : ι → E) (p : ι → ℝ) (hx : ∀ i, ‖x i‖ = 1) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ y : E, ‖y‖ = 1 → ∑ i, p i * ‖⟪x i, y⟫_𝕜‖ ^ 2 ≤ 1) :
    ∑ i, p i * g (x i) ≤ U := by
  let A := ContinuousLinearMap.id 𝕜 E - diagonal (𝕜 := 𝕜) x p
  have hA : A.toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.id.sub (diagonal_symmetric x p)
  obtain ⟨u, hu⟩ := spectral_diagonal hA
  let w := fun j => quad A (u j)
  have hq (y : E) : quad A y = ‖y‖^2 - ∑ i, p i * ‖⟪x i, y⟫_𝕜‖ ^ 2 := by
    rw [← quad_diagonal]
    simp [quad, A, inner_sub_left, inner_self_eq_norm_sq]
  have hw (j) : 0 ≤ w j := by
    unfold w
    rw [hq, u.norm_eq_one, one_pow]
    exact sub_nonneg.mpr (h _ (u.norm_eq_one j))
  have hr : resolution 𝕜 (Sum.elim x u) (Sum.elim p w) := by
    intro y
    rw [Fintype.sum_sum_type]
    change (∑ i, p i * ‖⟪x i, y⟫_𝕜‖ ^ 2) + (∑ j, w j * ‖⟪u j, y⟫_𝕜‖ ^ 2) = _
    rw [← quad_diagonal u w, show diagonal (𝕜 := 𝕜) u w = A from hu.symm, hq]
    ring
  have ht := hb _ _ _ (fun i => by cases i with
    | inl i => exact hx i
    | inr j => exact u.norm_eq_one j) (fun i => by cases i with
    | inl i => exact hp i
    | inr j => exact hw j) hr
  rw [Fintype.sum_sum_type] at ht
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hw j) (hg _ (u.norm_eq_one j))))).trans ht

section Support
variable [CompleteSpace H]

/-- Simultaneously dominate any finite list of lower bounds by one operator. -/
theorem support (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] {g : W → ℝ}
    (hg : ∀ x, ‖x‖ = 1 → 0 ≤ g x) (hb : budget 𝕜 g U) (hU : 0 < U)
    [Fintype ι] (x : ι → W) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ T : H →L[𝕜] H, T.IsPositive ∧ TraceLE T U ∧ ∀ i, g (x i) ≤ q T (x i) := by
  let z := fun i => (x i : H)
  by_cases h : Disjoint (readings 𝕜 z U) (Set.Ici (g ∘ x))
  · obtain ⟨p, hp, hl, hu⟩ := separate z hU _ h
    refine (not_lt_of_ge (subbudget hg hb x p hx hp ?_) hl).elim
    intro y hy
    let a := fun _ : Fin 1 => (y : H)
    have ha : Orthonormal 𝕜 a :=
      ⟨fun _ => hy, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    have ht : TraceLE (proj 𝕜 a) 1 := by simpa using (trace_proj ha).1
    let T := (U : 𝕜) • proj 𝕜 a
    have hT : TraceLE T U := by
      intro n b hbo
      simp only [T, q_scale, ← Finset.mul_sum]
      exact mul_le_of_le_one_right hU.le (ht n b hbo)
    have hh := hu (fun i => q T (z i))
      ⟨T, positive_scale (positive_proj _) hU.le, hT, fun _ => rfl⟩
    apply le_of_mul_le_mul_left _ hU
    rw [mul_one, Finset.mul_sum]
    apply le_trans _ hh
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    simp only [T, q_scale, q_proj, Fin.sum_univ_one, a, z, norm_inner_symm (𝕜 := 𝕜) (y : H)]
    change U * (p i * ‖⟪x i, y⟫_𝕜‖ ^ 2) = p i * (U * ‖⟪x i, y⟫_𝕜‖ ^ 2)
    ring
  obtain ⟨b, ⟨T, hp, ht, he⟩, hl⟩ := Set.not_disjoint_iff.mp h
  exact ⟨T, hp, ht, fun i => (hl i).trans_eq (he i).symm⟩

/-- Only one unchanged column is needed at a time. -/
def splitBounds (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (f : E → ℝ) (ε : ℝ) :=
  ∃ (g : E → ℝ) (c : ℝ), c ≤ 1 ∧ (∀ x, ‖x‖ = 1 → 0 ≤ g x) ∧ budget 𝕜 g (c + ε) ∧
    ∀ (u : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (j : Fin (Module.finrank 𝕜 E)),
      |(∑ i, g (u i)) - c| ≤ ε ∧
      |f (u j) - g (u j) + (∑ i, g (u i)) - c| ≤ ε

/-- Finite separation suffices: use the finitely many bases through the test points. -/
theorem local_of_split (hi : ¬ FiniteDimensional 𝕜 H) {f : H → ℝ}
    (hs : ∀ (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W], 0 < Module.finrank 𝕜 W →
      splitBounds 𝕜 (fun x : W => f x) ε) : LocalApprox 𝕜 f ε 1 := by
  intro s hunit
  obtain ⟨W, hW, hsub, hd, -⟩ := cofinal hi s
  have hd' : 0 < Module.finrank 𝕜 W := by omega
  let j : Fin (Module.finrank 𝕜 W) := ⟨0, hd'⟩
  let y := fun i : s => (⟨i.val, hsub _ i.property⟩ : W)
  choose u hu using fun i : s => basis_through (𝕜 := 𝕜) (x := y i)
    (Fintype.card_fin _).symm j (hunit i i.property)
  obtain ⟨g, c, hc, hg, hbudget, hm⟩ := hs W hd'
  have hce : 0 ≤ c + ε := by
    let b := stdOrthonormalBasis 𝕜 W
    exact (Finset.sum_nonneg fun i _ => mul_nonneg zero_le_one (hg _ (b.norm_eq_one i))).trans
      (hbudget _ b (fun _ => 1) b.norm_eq_one (fun _ => zero_le_one)
        (fun z => by simpa using b.sum_sq_norm_inner z))
  have hex : ∃ A : H →L[𝕜] H, A.IsPositive ∧ TraceLE A (c + ε) ∧
      ∀ i k, g (u i k) ≤ q A (u i k) := by
    rcases hce.eq_or_lt with h0 | hpos
    · obtain ⟨A, ha, ht', hz'⟩ := zero_reading (𝕜 := 𝕜)
        (fun a : s × Fin (Module.finrank 𝕜 W) => (u a.1 a.2 : H)) hce
      refine ⟨A, ha, ht', fun i k => ?_⟩
      have h := hbudget _ (u i) (fun _ => 1) (u i).norm_eq_one (fun _ => zero_le_one)
        (fun z => by simpa using (u i).sum_sq_norm_inner z)
      simp only [one_mul] at h
      have hh := Finset.single_le_sum (f := fun l => g (u i l))
        (fun l _ => hg _ ((u i).norm_eq_one l)) (Finset.mem_univ k)
      exact (hh.trans h).trans_eq (h0.symm.trans (hz' (i,k)).symm)
    obtain ⟨A, ha, ht', hz'⟩ := support W hg hbudget hpos
      (fun a : s × Fin (Module.finrank 𝕜 W) => u a.1 a.2) (fun a => (u a.1).norm_eq_one _)
    exact ⟨A, ha, ht', fun i k => hz' (i,k)⟩
  obtain ⟨A, ha, ht', hz'⟩ := hex
  refine ⟨A, ha, fun n w hw => (ht' n w hw).trans (by linarith), fun x hx => ?_⟩
  let i : s := ⟨x, hx⟩
  obtain ⟨h1, h2⟩ := hm (u i) j
  have htA := ht' _ (fun k => (u i k : H)) ⟨(u i).norm_eq_one,
    fun _ _ h => (u i).orthonormal.2 h⟩
  have hsingle := Finset.single_le_sum (f := fun l => q A (u i l) - g (u i l))
    (fun l _ => sub_nonneg.mpr (hz' i l)) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib] at hsingle
  change |f (y i) - q A (y i)| ≤ _
  rw [← hu i]
  obtain ⟨h11, h12⟩ := abs_le.mp h1
  obtain ⟨h21, h22⟩ := abs_le.mp h2
  dsimp only at hsingle h21 h22 htA
  exact abs_le.mpr ⟨by linarith! only [h21, hsingle, htA], by linarith! only [h22, h11, hz' i j]⟩

theorem from_split (hi : ¬ FiniteDimensional 𝕜 H) (he : 0 ≤ ε) {f : H → ℝ}
    (hb : BasisMass 𝕜 f ε)
    (hs : ∀ (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W], 0 < Module.finrank 𝕜 W →
      splitBounds 𝕜 (fun x : W => f x) ε) :
    ∃ T : H →L[𝕜] H, NormalDensity T ∧ ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ 3 * ε := by
  have hz : ε = 0 → FullMass 𝕜 f := by
    intro h
    obtain ⟨ι, b, ho, -, ha⟩ := hb.exists_hasSum_one h
    exact fullMass_of_hasSum ho ha
  have h := density hi he hz (local_of_split hi hs)
  norm_num at h
  exact h

end Support

section Average
variable [FiniteDimensional 𝕜 E] [CompleteSpace E]

local notation "G" => unitary (E →L[𝕜] E)

local instance unitaryGroupTopology : IsTopologicalGroup G where
  continuous_inv := continuous_induced_rng.mpr (continuous_star.comp continuous_subtype_val)

local instance unitaryCompact : CompactSpace G := by
  haveI : ProperSpace (E →L[𝕜] E) := FiniteDimensional.proper 𝕜 _
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : E →L[𝕜] E) 1).of_isClosed_subset
  · exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  · intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    exact T.opNorm_le_bound zero_le_one fun z => by
      rw [T.norm_map_of_mem_unitary hT, one_mul]

set_option maxHeartbeats 600000 in
lemma rotate {x y : E} (h : ‖x‖ = ‖y‖) :
    ∃ u : G, (u : E →L[𝕜] E) x = y := by
  by_cases hx : x = 0
  · have hy := norm_eq_zero.mp (h.symm.trans (by simp [hx]))
    exact ⟨1, by rw [hx, hy, map_zero]⟩
  have hy : y ≠ 0 := norm_pos_iff.mp (h ▸ norm_pos_iff.mpr hx)
  haveI : Nontrivial E := ⟨x, 0, hx⟩
  let j : Fin (Module.finrank 𝕜 E) := ⟨0, Module.finrank_pos⟩
  obtain ⟨a, ha⟩ := basis_through (𝕜 := 𝕜) (Fintype.card_fin _).symm j
    (norm_smul_inv_norm (𝕜 := 𝕜) hx)
  obtain ⟨b, hb⟩ := basis_through (𝕜 := 𝕜) (Fintype.card_fin _).symm j
    (norm_smul_inv_norm (𝕜 := 𝕜) hy)
  let L := a.repr.trans b.repr.symm
  refine ⟨unitary.linearIsometryEquiv.symm L, ?_⟩
  change L x = y
  have hl : L (a j) = b j := by
    apply b.repr.injective
    simp [L]
  rw [ha, hb, map_smul, h] at hl
  exact smul_right_injective _ (inv_ne_zero (by simp [hy] : (↑‖y‖ : 𝕜) ≠ 0)) hl

/-- Inverting the random element makes left invariance sufficient. -/
lemma invariant_average :
    ∃ (m : (E → ℝ) → E → ℝ),
      (∀ f x y, ‖x‖ = ‖y‖ → m f x = m f y) ∧
      (∀ f, m f 0 = f 0) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (R : Ω → E ≃ₗᵢ[𝕜] E), (∀ x, @Measurable Ω E _ (borel E) (fun u => R u x)) ∧
        ∀ f x, m f x = ∫ u, f (R u x) ∂μ := by
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  let R := fun u : G => unitary.linearIsometryEquiv (u⁻¹)
  refine ⟨fun f x => ∫ u, f (R u x) ∂μ, ?_, ?_, G, inferInstance, μ, inferInstance, R, ?_,
    fun _ _ => rfl⟩
  · intro f x y he
    obtain ⟨v, rfl⟩ := rotate (𝕜 := 𝕜) he
    have hm := integral_mul_left_eq_self (μ := μ) (fun u => f (R u x)) v⁻¹
    refine hm.symm.trans ?_
    apply integral_congr_ae
    filter_upwards with u
    simp only [R, mul_inv_rev, inv_inv, map_mul]
    rfl
  · intro f
    simp [Measure.real]
  · intro x
    letI := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    exact ((continuous_subtype_val.comp continuous_inv).clm_apply
      (continuous_const (y := x))).measurable

end Average


section Compression
variable [FiniteDimensional 𝕜 E] [CompleteSpace E]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
lemma orth_sum (S : Submodule 𝕜 E) (a c : S) (b d : Sᗮ) :
    ⟪(a : E) + b, (c : E) + d⟫_𝕜 = ⟪a, c⟫_𝕜 + ⟪b, d⟫_𝕜 := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    (S.mem_orthogonal _).mp d.property _ a.property,
    inner_eq_zero_symm.mp ((S.mem_orthogonal _).mp b.property _ c.property), add_zero, zero_add]
  rfl

/-- A single random isometry acts on all complementary components. -/
lemma orbit (S : Submodule 𝕜 E) {f : E → ℝ} {c : ℝ}
    (hm : @Measurable E ℝ (borel E) _ f)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hf : Frames 𝕜 (Fin (Module.finrank 𝕜 E)) f c ε)
    (hd : 0 < Module.finrank 𝕜 E) :
    ∃ F : S → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ c + ε) ∧
      (∀ x : S, ‖x‖ = 1 → F x = f x) ∧
      ∀ (b : Fin (Module.finrank 𝕜 E) → E), Orthonormal 𝕜 b →
        |(∑ i, F (S.orthogonalProjection (b i))) - c| ≤ ε := by
  letI := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  letI := borel Sᗮ
  haveI : BorelSpace Sᗮ := ⟨rfl⟩
  haveI : Nonempty (Fin (Module.finrank 𝕜 E)) := ⟨⟨0, hd⟩⟩
  have hu {z : E} (h : ‖z‖ = 1) := frame_point_le (Fintype.card_fin _).symm hf hn h
  obtain ⟨m, he, hz, Ω, mΩ, μ, hμ, R, hR, hmean⟩ := invariant_average (𝕜 := 𝕜) (E := Sᗮ)
  let A := fun (z : E) (u : Ω) => (S.orthogonalProjection z : E) +
    (R u (Sᗮ.orthogonalProjection z) : E)
  have hi (z w : E) (u : Ω) : ⟪A z u, A w u⟫_𝕜 = ⟪z,w⟫_𝕜 := by
    unfold A
    rw [orth_sum, LinearIsometryEquiv.inner_map_map, ← orth_sum,
      S.orthogonalProjection_add_orthogonalProjection_orthogonal,
      S.orthogonalProjection_add_orthogonalProjection_orthogonal]
  have hnorm (z : E) (u : Ω) : ‖A z u‖ = ‖z‖ := by
    have h := congrArg RCLike.re (hi z z u)
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (A z u), norm_nonneg z]
  have hint (z : E) (h : ‖z‖ = 1) : Integrable (fun u => f (A z u)) μ := by
    have hm' : Measurable (A z) := (continuous_const.add continuous_subtype_val).measurable.comp (hR _)
    refine (integrable_const (c + ε)).mono' (hm.comp hm').aestronglyMeasurable ?_
    filter_upwards with u
    have h' := (hnorm z u).trans h
    exact (Real.norm_of_nonneg (hn _ h')).le.trans (hu h')
  let P := fun x : S => ∃ z : E, ‖z‖ = 1 ∧ S.orthogonalProjection z = x
  let F := fun x : S => if h : P x then ∫ u, f (A h.choose u) ∂μ else 0
  have hF (z : E) (h : ‖z‖ = 1) : F (S.orthogonalProjection z) = ∫ u, f (A z u) ∂μ := by
    have hp : P (S.orthogonalProjection z) := ⟨z,h,rfl⟩
    unfold F
    rw [dif_pos hp]
    obtain ⟨hw, hw'⟩ := hp.choose_spec
    have hn' : ‖Sᗮ.orthogonalProjection hp.choose‖ = ‖Sᗮ.orthogonalProjection z‖ := by
      have h1 := Submodule.norm_sq_eq_add_norm_sq_projection hp.choose S
      rw [hw', hw] at h1
      nlinarith [Submodule.norm_sq_eq_add_norm_sq_projection z S,
        norm_nonneg (Sᗮ.orthogonalProjection hp.choose), norm_nonneg (Sᗮ.orthogonalProjection z)]
    have hh := he (fun w : Sᗮ => f ((S.orthogonalProjection z : E) + w)) _ _ hn'
    rw [hmean, hmean] at hh
    unfold A
    rw [hw']
    exact hh
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    by_cases h : P x
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hF _ hz]
      refine ⟨integral_nonneg fun u => hn _ ((hnorm z u).trans hz), ?_⟩
      simpa [Measure.real] using integral_mono (hint z hz) (integrable_const (μ := μ) (c + ε))
        (fun u => hu ((hnorm z u).trans hz))
    have hc := hu ((stdOrthonormalBasis 𝕜 E).norm_eq_one ⟨0,hd⟩)
    simp [F, h, (hn _ ((stdOrthonormalBasis 𝕜 E).norm_eq_one ⟨0,hd⟩)).trans hc]
  · intro x hx
    have hh := hF (x : E) hx
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self] at hh
    rw [hh]
    have h0 : Sᗮ.orthogonalProjection (x : E) = 0 :=
      Submodule.orthogonalProjection_mem_subspace_orthogonal_precomplement_eq_zero x.property
    simp [A, h0, Submodule.orthogonalProjection_mem_subspace_eq_self, Measure.real]
  · intro b hb
    have ho (u : Ω) : Orthonormal 𝕜 (fun i => A (b i) u) :=
      ⟨fun i => (hnorm _ _).trans (hb.1 i), fun _ _ hij => (hi _ _ _).trans (hb.2 hij)⟩
    simp_rw [fun i => hF _ (hb.1 i)]
    rw [← integral_finset_sum _ (fun i _ => hint _ (hb.1 i))]
    exact mean_bounds (integrable_finset_sum _ fun i _ => hint _ (hb.1 i))
      (fun u => hf _ (ho u))

end Compression

section Dilation
variable [FiniteDimensional 𝕜 E] [Fintype ι]

/-- Extend the analysis isometry and pull the coordinate basis back. -/
lemma complete_columns (S : Submodule 𝕜 E) (w : ι → S)
    (hw : ∀ y : S, ∑ i, ‖⟪w i, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2)
    (hd : Fintype.card ι = Module.finrank 𝕜 E) :
    ∃ b : ι → E, Orthonormal 𝕜 b ∧ ∀ i, S.orthogonalProjection (b i) = w i := by
  let a := (stdOrthonormalBasis 𝕜 E).reindex (Fintype.equivFinOfCardEq hd).symm
  let l : S →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι :=
    { toFun := fun y => (WithLp.equiv 2 (ι → 𝕜)).symm (fun i => ⟪w i,y⟫_𝕜)
      map_add' := by
        intro x y
        ext i
        exact inner_add_right _ _ _
      map_smul' := by
        intro r x
        ext i
        exact inner_smul_right _ _ _
      norm_map' := by
        intro y
        rw [PiLp.norm_eq_of_L2]
        change Real.sqrt (∑ i, ‖⟪w i,y⟫_𝕜‖ ^ 2) = _
        rw [hw, Real.sqrt_sq (norm_nonneg _)] }
  let L := a.repr.symm.toLinearIsometry.comp l
  let T := L.extend.toLinearIsometryEquiv rfl
  refine ⟨fun i => T.symm (a i), (a.map T.symm).orthonormal, fun i => ?_⟩
  apply ext_inner_right 𝕜
  intro y
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,
    ← T.inner_map_map, T.apply_symm_apply]
  have he : T (y : E) = a.repr.symm (l y) := L.extend_apply y
  rw [he, ← a.repr_apply_apply, a.repr.apply_symm_apply]
  rfl

lemma padded (S : Submodule 𝕜 E) (F : S → ℝ) {c : ℝ}
    (h : ∀ b : Fin (Module.finrank 𝕜 E) → E, Orthonormal 𝕜 b →
      |(∑ i, F (S.orthogonalProjection (b i))) - c| ≤ ε)
    (w : ι → S) (hw : ∀ y : S, ∑ i, ‖⟪w i, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2)
    (hd : Fintype.card ι ≤ Module.finrank 𝕜 E) :
    |(∑ i, F (w i)) + ((Module.finrank 𝕜 E : ℝ) - Fintype.card ι) * F 0 - c| ≤ ε := by
  let n := Module.finrank 𝕜 E - Fintype.card ι
  let v : ι ⊕ Fin n → S := Sum.elim w (fun _ => 0)
  have hv (y : S) : ∑ i, ‖⟪v i, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2 := by
    simpa [v, Fintype.sum_sum_type] using hw y
  have hc : Fintype.card (ι ⊕ Fin n) = Module.finrank 𝕜 E := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hd]
  obtain ⟨b, hb, he⟩ := complete_columns S v hv hc
  let e := (Fintype.equivFinOfCardEq hc).symm
  have ha := h _ (hb.comp e e.injective)
  change |(∑ i, F (S.orthogonalProjection (b (e i)))) - c| ≤ ε at ha
  simp_rw [he] at ha
  rw [e.sum_comp (fun j => F (v j)), Fintype.sum_sum_type] at ha
  simpa [v, n, Nat.cast_sub hd] using ha

end Dilation

/-- Measurability of the zero extension on each finite subspace. -/
def finiteBorel (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (f : H → ℝ) :=
  ∀ V : Submodule 𝕜 H, FiniteDimensional 𝕜 V →
    @Measurable V ℝ (borel V) _ (fun x : V => if ‖x‖ = 1 then f x else 0)

variable (𝕜) in
def ParsevalList [Fintype ι] (w : ι → E) :=
  ∀ y : E, ∑ i, ‖⟪w i, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2

lemma finite_orbit {f : H → ℝ} (hi : ¬ FiniteDimensional 𝕜 H)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass 𝕜 f ε) (hm : finiteBorel 𝕜 f)
    (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] (hd : 0 < Module.finrank 𝕜 W) (n : ℕ) :
    ∃ (F : W → ℝ) (c : ℝ), c ≤ 1 ∧ (∀ x, 0 ≤ F x ∧ F x ≤ 1 + ε) ∧
      (∀ x : W, ‖x‖ = 1 → F x = f x) ∧
      ∀ (ι : Type) [Fintype ι] (w : ι → W), ParsevalList 𝕜 w →
        Fintype.card ι ≤ Module.finrank 𝕜 W + n →
        |(∑ i, F (w i)) + (((Module.finrank 𝕜 W : ℝ) + n) - Fintype.card ι) * F 0 - c| ≤ ε := by
  obtain ⟨V, hV, hsub, hdim⟩ := enlarge hi W n
  letI : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  obtain ⟨c, hc, hframe⟩ := hb.frames hn V
  let f' := fun x : V => if ‖x‖ = 1 then f x else 0
  have hn' (x : V) (hx : ‖x‖ = 1) : 0 ≤ f' x := by
    rw [show f' x = f x from if_pos hx]
    exact hn _ hx
  have hf : Frames 𝕜 (Fin (Module.finrank 𝕜 V)) f' c ε := by
    intro b h
    have he (i) : f' (b i) = f (b i) := if_pos (h.1 i)
    simp_rw [he]
    exact hframe b h
  let L : W →ₗᵢ[𝕜] V := ⟨Submodule.inclusion hsub, fun _ => rfl⟩
  let S := LinearMap.range L.toLinearMap
  let e : W ≃ₗᵢ[𝕜] S := L.equivRange
  obtain ⟨F, hF, hunit, hcol⟩ := orbit S (hm V hV) hn' hf (by omega)
  refine ⟨F ∘ e, c, hc, fun x => ⟨(hF _).1, (hF _).2.trans (by linarith)⟩, ?_, ?_⟩
  · intro x hx
    rw [Function.comp_apply, hunit _ ((e.norm_map _).trans hx)]
    exact if_pos ((e.norm_map _).trans hx)
  · intro ι _ w hw hk
    have hr : ParsevalList 𝕜 (e ∘ w) := by
      intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      exact hw z
    have h := padded S F hcol _ hr (by omega)
    rw [hdim, Nat.cast_add] at h
    simp only [Function.comp_apply, map_zero]
    exact h


private def along := Ultrafilter.of (atTop : Filter ℕ)

private lemma converge (a : ℕ → ℝ) {l u : ℝ}
    (ha : ∀ n, l ≤ a n ∧ a n ≤ u) :
    ∃ z, (l ≤ z ∧ z ≤ u) ∧ Tendsto a (along : Filter ℕ) (𝓝 z) := by
  have h : Set.Icc l u ∈ along.map a := by
    change ∀ᶠ n in (along : Filter ℕ), a n ∈ Set.Icc l u
    exact Eventually.of_forall ha
  obtain ⟨z, hz, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  rw [Ultrafilter.coe_map] at hl
  exact ⟨z, hz, hl⟩

private lemma late (k : ℕ) : ∀ᶠ n in (along : Filter ℕ), k ≤ n :=
  (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)

private lemma vanishes {a : ℕ → ℝ} {z C : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, n * a n ≤ C)
    (hl : Tendsto a (along : Filter ℕ) (𝓝 z)) : z = 0 := by
  refine le_antisymm ?_ (ge_of_tendsto hl (Eventually.of_forall ha))
  by_contra! hz
  obtain ⟨k, hk⟩ := exists_nat_gt (C / z)
  apply (not_le_of_gt ((div_lt_iff₀ hz).mp hk))
  apply le_of_tendsto (hl.const_mul (k : ℝ))
  filter_upwards [late k] with n hn
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (ha n)).trans (hb n)


/-- The tail limit is taken before any subdivision of the columns. -/
theorem all_lists {f : H → ℝ} (hi : ¬ FiniteDimensional 𝕜 H)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass 𝕜 f ε) (hm : finiteBorel 𝕜 f)
    (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] (hd : 0 < Module.finrank 𝕜 W) :
    ∃ (F : W → ℝ) (c : ℝ), c ≤ 1 ∧ (∀ x, 0 ≤ F x) ∧
      (∀ x : W, ‖x‖ = 1 → F x = f x) ∧
      ∀ (ι : Type) [Fintype ι] (w : ι → W), ParsevalList 𝕜 w →
        |(∑ i, F (w i)) - c| ≤ ε := by
  choose A b hb' hA he hl using finite_orbit hi hn hb hm W hd
  let d := Module.finrank 𝕜 W
  let s := fun n : ℕ => b n - n * A n 0
  have hs (n : ℕ) : -ε ≤ s n ∧ s n ≤ 1 := by
    let u := stdOrthonormalBasis 𝕜 W
    have h := hl n _ u u.sum_sq_norm_inner (by simp)
    rw [Fintype.card_fin, add_sub_cancel_left] at h
    have h0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hA n (u i)).1)
    unfold s
    constructor
    · linarith [(abs_le.mp h).2]
    · exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (hA n 0).1)).trans (hb' n)
  obtain ⟨c, hc, hcl⟩ := converge s hs
  choose F hF hFl using fun x => converge (fun n => A n x) (fun n => hA n x)
  have hz : F 0 = 0 := vanishes (C := 1 + ε) (fun n => (hA n 0).1)
    (fun n => by have h := (hs n).1; unfold s at h; linarith [hb' n]) (hFl 0)
  refine ⟨F, c, hc.2, fun x => (hF x).1, fun x hx =>
    tendsto_nhds_unique (hFl x) (by simp_rw [fun n => he n x hx]; exact tendsto_const_nhds), ?_⟩
  intro ι _ w hw
  have ht := (((tendsto_finset_sum Finset.univ (fun i _ => hFl (w i))).add
    ((hFl 0).const_mul ((d : ℝ) - Fintype.card ι))).sub hcl).abs
  rw [hz, mul_zero, add_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [late (Fintype.card ι)] with n h
  have hh := hl n _ w hw (by omega)
  change |(∑ i, A n (w i)) + ((d : ℝ) - Fintype.card ι) * A n 0 - s n| ≤ ε
  convert hh using 2
  unfold d s
  ring

section Subdivision
variable [FiniteDimensional 𝕜 E]

variable (𝕜) in
def piece (x : E) (t : ℝ) : E := (Real.sqrt t : 𝕜) • x

omit [FiniteDimensional 𝕜 E] in
lemma piece_sq (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪piece 𝕜 x t, y⟫_𝕜‖ ^ 2 = t * ‖⟪x, y⟫_𝕜‖ ^ 2 := by
  rw [piece, inner_smul_left, RCLike.conj_ofReal, norm_mul, mul_pow, RCLike.norm_ofReal,
    sq_abs, Real.sq_sqrt ht]

variable (𝕜) in
def charge (F : E → ℝ) (x : E) (n : ℕ) : ℝ :=
  n * F (piece 𝕜 x (1 / (n : ℝ)))

variable (𝕜) in
def listBounds (F : E → ℝ) (c ε : ℝ) :=
  ∀ (ι : Type) [Fintype ι] (w : ι → E), ParsevalList 𝕜 w → |(∑ i, F (w i)) - c| ≤ ε

variable {F : E → ℝ} {c : ℝ}

omit [FiniteDimensional 𝕜 E] in
lemma copies (hl : listBounds 𝕜 F c ε)
    (u : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (n : Fin (Module.finrank 𝕜 E) → ℕ) (hn : ∀ i, 0 < n i) :
    |(∑ i, charge 𝕜 F (u i) (n i)) - c| ≤ ε := by
  let w := fun a : (Σ i, Fin (n i)) => piece 𝕜 (u a.1) (1 / (n a.1 : ℝ))
  have hw : ParsevalList 𝕜 w := by
    intro y
    rw [Fintype.sum_sigma, ← u.sum_sq_norm_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (n i : ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
    simp only [w, piece_sq _ _ (by positivity : 0 ≤ 1 / (n i : ℝ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := hl _ _ hw
  rw [Fintype.sum_sigma] at h
  simpa [charge, w] using h

omit [FiniteDimensional 𝕜 E] in
lemma copies_pos (hn : ∀ x, 0 ≤ F x) (x : E) (n : ℕ) : 0 ≤ charge 𝕜 F x n :=
  mul_nonneg (Nat.cast_nonneg _) (hn _)


/-- The same ultrafilter works for the charges of all unit vectors. -/
lemma charge_limit (hn : ∀ x, 0 ≤ F x) (hl : listBounds 𝕜 F c ε)
    (hd : 0 < Module.finrank 𝕜 E) :
    ∃ g : E → ℝ, ∀ x, ‖x‖ = 1 →
      0 ≤ g x ∧ Tendsto (charge 𝕜 F x) (along : Filter ℕ) (𝓝 (g x)) := by
  have hex (x : E) : ∃ a : ℝ, ‖x‖ = 1 →
      0 ≤ a ∧ Tendsto (charge 𝕜 F x) (along : Filter ℕ) (𝓝 a) := by
    by_cases hx : ‖x‖ = 1
    · let j : Fin (Module.finrank 𝕜 E) := ⟨0, hd⟩
      obtain ⟨u, hu⟩ := basis_through (𝕜 := 𝕜) (Fintype.card_fin _).symm j hx
      have hb (n : ℕ) : charge 𝕜 F x n ≤ c + ε := by
        have h (m : ℕ) (hm : 0 < m) : ∑ i, charge 𝕜 F (u i) m ≤ c + ε := by
          have hh := (abs_le.mp (copies hl u (fun _ => m) (fun _ => hm))).2
          linarith
        rcases n.eq_zero_or_pos with rfl | hpos
        · simp only [charge, Nat.cast_zero, zero_mul]
          exact (Finset.sum_nonneg (fun i _ => copies_pos (𝕜 := 𝕜) hn (u i) 1)).trans
            (h 1 one_pos)
        rw [← hu]
        exact (Finset.single_le_sum (f := fun i => charge 𝕜 F (u i) n)
          (fun i _ => copies_pos hn _ _) (Finset.mem_univ j)).trans (h n hpos)
      obtain ⟨a, ha, ha'⟩ := converge _ (fun n => ⟨copies_pos hn x n, hb n⟩)
      exact ⟨a, fun _ => ⟨ha.1, ha'⟩⟩
    exact ⟨0, fun h => (hx h).elim⟩
  choose g hg using hex
  exact ⟨g, hg⟩

def rounded (p : ℝ) (n : ℕ) := ⌊(n : ℝ) * p⌋₊

lemma round_le {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : 0 < n) :
    (rounded p n : ℝ) / n ≤ p := by
  rw [div_le_iff₀ (by positivity), mul_comm p]
  exact Nat.floor_le (by positivity)

private lemma round_limit {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ => (rounded p n : ℝ) / n) (along : Filter ℕ) (𝓝 p) := by
  have hlo : Tendsto (fun n : ℕ => p - 1 / (n : ℝ)) (along : Filter ℕ) (𝓝 p) := by
    simpa [along] using (tendsto_const_nhds (x := p)).sub
      (tendsto_one_div_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [late 1] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', mul_comm p]
    exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
  · filter_upwards [late 1] with n hn
    exact round_le hp hn

omit [FiniteDimensional 𝕜 E] in
lemma truncated (hn : ∀ x, 0 ≤ F x) (hl : listBounds 𝕜 F c ε)
    [Fintype ι] (x : ι → E) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hr : resolution 𝕜 x p) {n : ℕ} (hn' : 0 < n) :
    ∑ i, ((rounded (p i) n : ℝ) / n) * charge 𝕜 F (x i) n ≤ c + ε := by
  let r := fun i => rounded (p i) n
  let d := fun i => p i - (r i : ℝ) / n
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (round_le (hp i) hn')
  let w := fun a : (Σ i, Option (Fin (r i))) =>
    Option.elim a.2 (piece 𝕜 (x a.1) (d a.1)) (fun _ => piece 𝕜 (x a.1) (1 / (n : ℝ)))
  have hw : ParsevalList 𝕜 w := by
    intro y
    rw [Fintype.sum_sigma, ← hr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option]
    simp only [w, Option.elim, piece_sq _ _ (hd i),
      piece_sq _ _ (by positivity : 0 ≤ 1 / (n : ℝ)), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold d
    ring
  have hu := (abs_le.mp (hl _ _ hw)).2
  rw [Fintype.sum_sigma] at hu
  apply le_trans _ (sub_le_iff_le_add'.mp hu)
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_option]
  refine le_trans ?_ (le_add_of_nonneg_left (hn _))
  simp only [w, Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    charge, r]
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]

/-- A second common limit. For a general resolution only an upper bound
is needed: discard the nonnegative remainders after applying the list bound. -/
theorem subdivision {f : E → ℝ} (hd : 0 < Module.finrank 𝕜 E)
    (hc : c ≤ 1) (hn : ∀ x, 0 ≤ F x) (hf : ∀ x, ‖x‖ = 1 → F x = f x)
    (hl : listBounds 𝕜 F c ε) : splitBounds 𝕜 f ε := by
  obtain ⟨g, hg⟩ := charge_limit hn hl hd
  refine ⟨g, c, hc, fun x hx => (hg x hx).1, ?_, ?_⟩
  · intro I _ x p hx hp hr
    have ht := tendsto_finset_sum Finset.univ fun i _ =>
      (round_limit (hp i)).mul (hg _ (hx i)).2
    apply le_of_tendsto ht
    filter_upwards [late 1] with n h
    exact truncated hn hl x p hp hr h
  intro u j
  have ht := tendsto_finset_sum Finset.univ fun i _ => (hg _ (u.norm_eq_one i)).2
  constructor
  · apply le_of_tendsto (ht.sub_const c).abs
    filter_upwards [late 1] with n h
    exact copies hl u (fun _ => n) (fun _ => h)
  have hj := (hg _ (u.norm_eq_one j)).2
  apply le_of_tendsto (((hj.const_sub (f (u j))).add ht).sub_const c).abs
  filter_upwards [late 1] with n h
  let m := fun i => if i = j then 1 else n
  have hm (i) : 0 < m i := by unfold m; split <;> omega
  have hh := copies hl u m hm
  have he (i) : charge 𝕜 F (u i) (m i) = charge 𝕜 F (u i) n +
      (if i = j then f (u j) - charge 𝕜 F (u j) n else 0) := by
    by_cases hij : i = j
    · subst i
      simp [m, charge, piece, hf _ (u.norm_eq_one j)]
    · simp [m, hij]
  simp_rw [he] at hh
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), add_comm] at hh
  exact hh

end Subdivision

/-- Local uniform approximation by a positive operator before trace repair. -/
theorem local_split [CompleteSpace H] {f : H → ℝ} (hi : ¬ FiniteDimensional 𝕜 H)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass 𝕜 f ε) (hm : finiteBorel 𝕜 f)
    (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] (hd : 0 < Module.finrank 𝕜 W) :
    splitBounds 𝕜 (fun x : W => f x) ε := by
  obtain ⟨F,c,hc,hF,hf,hl⟩ := all_lists hi hn hb hm W hd
  exact subdivision hd hc hF hf hl

theorem three [CompleteSpace H] {f : H → ℝ} (hi : ¬ FiniteDimensional 𝕜 H)
    (he : 0 ≤ ε) (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hb : BasisMass 𝕜 f ε) (hm : finiteBorel 𝕜 f) :
    ∃ T : H →L[𝕜] H, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ 3 * ε :=
  from_split hi he hb fun W _ hd => local_split hi hn hb hm W hd

theorem sequence_three {f : Space 𝕜 → ℝ} (he : 0 ≤ ε)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass 𝕜 f ε) (hm : finiteBorel 𝕜 f) :
    ∃ T : Space 𝕜 →L[𝕜] Space 𝕜, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ 3 * ε :=
  three (infinite_dimensional 𝕜) he hn hb hm

section Repair
variable [CompleteSpace H]

/-- A one-sided trace correction preserves any upper bound on the deficit. -/
lemma increase (hi : ¬ FiniteDimensional 𝕜 H) (he : 0 < ε)
    {A : H →L[𝕜] H} (hp : A.IsPositive) (ht : TraceLE A 1) :
    ∃ T : H →L[𝕜] H, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → q A x ≤ q T x ∧ q T x ≤ q A x + ε := by
  let S := {r : ℝ | TraceLE A r}
  have hm : 1 ∈ S := ht
  have hl : 0 ∈ lowerBounds S := by
    intro r hr
    have hw : Orthonormal 𝕜 (fun _ : Fin 0 => (0 : H)) :=
      ⟨fun i => i.elim0, fun i => i.elim0⟩
    simpa using hr 0 _ hw
  let a := sInf S
  have ha : HasTrace A a :=
    ⟨fun n w hw => le_csInf ⟨1,hm⟩ (fun _ hr => hr n w hw),
      fun _ hr => csInf_le ⟨0,hl⟩ hr⟩
  have ha0 : 0 ≤ a := le_csInf ⟨1,hm⟩ hl
  have ha1 : a ≤ 1 := ha.2 _ ht
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  obtain ⟨v, hv⟩ := large_frame hi n
  let r := (1 - a) / (n : ℝ)
  have hr : 0 ≤ r := div_nonneg (by linarith) hn'.le
  have hr' : r ≤ ε := by
    unfold r
    rw [div_le_iff₀ hn']
    linarith [(div_lt_iff₀ he).mp hn]
  have heq : a + r * n = 1 := by
    rw [show r * n = 1 - a from div_mul_cancel₀ _ hn'.ne']
    ring
  let T := A + (r : 𝕜) • proj 𝕜 v
  have hq (x : H) : q T x = q A x + r * q (proj 𝕜 v) x := by
    unfold T
    rw [q_add, q_scale]
  have htr : HasTrace T 1 := by
    constructor
    · intro k w hw
      simp only [hq, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact (add_le_add (ha.1 k w hw)
        (mul_le_mul_of_nonneg_left ((trace_proj hv).1 k w hw) hr)).trans_eq heq
    obtain ⟨ι, b, hb, hc⟩ := exists_complete 𝕜 H
    have hs := (trace_formula hb hc hp ha).add
      ((trace_formula hb hc (positive_proj v) (trace_proj hv)).mul_left r)
    rw [heq] at hs
    have hsum : HasSum (fun i => q T (b i)) 1 := by simp_rw [hq]; exact hs
    exact fullMass_of_hasSum (f := q T) hb hsum
  refine ⟨T, ⟨hp.add (positive_scale (positive_proj _) hr), htr⟩, fun x hx => ?_⟩
  rw [hq]
  have hp0 : 0 ≤ q (proj 𝕜 v) x := (positive_proj v).2 x
  have hpx : q (proj 𝕜 v) x ≤ 1 := by
    rw [q_proj]
    simpa [hx] using hv.sum_inner_products_le (s := Finset.univ) x
  exact ⟨le_add_of_nonneg_right (mul_nonneg hr hp0), add_le_add le_rfl
    ((mul_le_of_le_one_right hr hpx).trans hr')⟩

omit [CompleteSpace H] in
lemma point_bound {f : H → ℝ} (hi : ¬ FiniteDimensional 𝕜 H)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass 𝕜 f ε)
    (x : H) (hx : ‖x‖ = 1) : f x ≤ 1 + ε := by
  obtain ⟨V,hV,hs,hd,-⟩ := cofinal hi {x}
  haveI : Nonempty (Fin (Module.finrank 𝕜 V)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, hc, hf⟩ := hb.frames hn V
  have hfr : Frames 𝕜 (Fin (Module.finrank 𝕜 V)) (fun z : V => f z) c ε := hf
  exact (frame_point_le (Fintype.card_fin _).symm hfr (fun _ h => hn _ h)
    (x := ⟨x, hs x (Finset.mem_singleton_self _)⟩) hx).trans (by linarith)

/-- Scale by the uniform trace ceiling first, then add a positive correction. -/
theorem better_of_local {f : H → ℝ} (hi : ¬ FiniteDimensional 𝕜 H)
    (he : 0 < ε) (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass 𝕜 f ε)
    (hl : LocalApprox 𝕜 f ε 1) :
    ∃ T : H →L[𝕜] H, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ ε + 2 * ε / (1 + ε) := by
  obtain ⟨B,hp,ht,ha⟩ := globalApprox hl
  let s := 1 + ε
  have hs : 0 < s := by unfold s; positivity
  let A := ((s⁻¹ : ℝ) : 𝕜) • B
  have hq (x : H) : q A x = q B x / s := by
    unfold A
    rw [q_scale, inv_mul_eq_div]
  have htr : TraceLE A 1 := by
    intro n w hw
    simp only [hq, ← Finset.sum_div]
    exact (div_le_one hs).mpr (ht n w hw)
  obtain ⟨T,hd,hT⟩ := increase hi he (positive_scale hp (inv_nonneg.mpr hs.le)) htr
  refine ⟨T,hd, fun x hx => abs_le.mpr ?_⟩
  have h₁ := (hT x hx).1
  have h₂ := (hT x hx).2
  rw [hq] at h₁ h₂
  have h₃ := (le_div_iff₀ hs).mp (sub_le_iff_le_add.mpr h₂)
  have h₄ := (div_le_iff₀ hs).mp h₁
  have h₅ := mul_nonneg he.le (hn x hx)
  have h₆ := mul_le_mul_of_nonneg_left (point_bound hi hn hb x hx) he.le
  obtain ⟨h₇,h₈⟩ := abs_le.mp (ha x hx)
  unfold s at h₃ h₄
  constructor
  · rw [neg_le, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith

end Repair

/-- This condition only sees the restrictions to unit spheres. -/
def sphereBorel (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (f : H → ℝ) :=
  ∀ V : Submodule 𝕜 H, FiniteDimensional 𝕜 V →
    @Measurable _ ℝ (borel {x : V // ‖x‖ = 1}) _
      (fun x : {x : V // ‖x‖ = 1} => f x.val)

lemma sphereBorel_iff {f : H → ℝ} : sphereBorel 𝕜 f ↔ finiteBorel 𝕜 f := by
  constructor
  · intro h V hV
    letI := borel V
    haveI : BorelSpace V := ⟨rfl⟩
    let S := {x : V | ‖x‖ = 1}
    have hS : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
    have hv : Measurable (fun x : S => f (x.val : H)) := by
      rw [BorelSpace.measurable_eq (α := S)]
      exact h V hV
    apply measurable_of_restrict_of_restrict_compl hS
    · convert hv using 1
      ext x
      exact if_pos x.property
    · convert (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : ↥Sᶜ => (0 : ℝ))) using 1
      ext x
      exact if_neg x.property
  · intro h V hV
    letI := borel V
    haveI : BorelSpace V := ⟨rfl⟩
    let S := {x : V | ‖x‖ = 1}
    have hv : Measurable (fun x : S => f (x.val : H)) := by
      have hv := (h V hV).comp (measurable_subtype_coe (p := fun x : V => ‖x‖ = 1))
      convert hv using 1
      ext x
      exact (if_pos x.property).symm
    rw [BorelSpace.measurable_eq (α := S)] at hv
    exact hv

lemma sphereBorel_of_global {f : H → ℝ} (h : @Measurable H ℝ (borel H) _ f) :
    sphereBorel 𝕜 f := by
  apply sphereBorel_iff.mpr
  intro V _
  letI := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  exact Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
    (h.comp continuous_subtype_val.measurable) measurable_const

/-- The true sequence space, with just the finite sphere measurability and
complete basis hypotheses. Even the sign of the tolerance follows from them. -/
theorem sharp_upper {f : Space 𝕜 → ℝ}
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass 𝕜 f ε) (hm : sphereBorel 𝕜 f) :
    ∃ T : Space 𝕜 →L[𝕜] Space 𝕜, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ 3 * ε := by
  obtain ⟨a, -, ha⟩ := coordinate_mass hb
  exact sequence_three ((abs_nonneg _).trans ha) hn hb (sphereBorel_iff.mp hm)

/-- Strict improvement at every positive tolerance. -/
theorem strict_upper [CompleteSpace H] {f : H → ℝ} (hi : ¬ FiniteDimensional 𝕜 H)
    (he : 0 < ε) (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hb : BasisMass 𝕜 f ε) (hm : sphereBorel 𝕜 f) :
    ε + 2 * ε / (1 + ε) < 3 * ε ∧
      ∃ T : H →L[𝕜] H, NormalDensity T ∧
        ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ ε + 2 * ε / (1 + ε) := by
  constructor
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    nlinarith
  · exact better_of_local hi he hn hb
      (local_of_split hi fun W _ hW => local_split hi hn hb (sphereBorel_iff.mp hm) W hW)

def coefficients (𝕜 : Type) [RCLike 𝕜] : Set ℝ :=
  {C | ∀ (ε : ℝ) (f : Space 𝕜 → ℝ), (∀ x, ‖x‖ = 1 → 0 ≤ f x) →
    BasisMass 𝕜 f ε → sphereBorel 𝕜 f →
    ∃ T : Space 𝕜 →L[𝕜] Space 𝕜, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ C * ε}

/-- Optimal uniform coefficient, with no symmetry hypothesis on the input. -/
theorem optimal (𝕜 : Type) [RCLike 𝕜] : IsLeast (coefficients 𝕜) 3 := by
  refine ⟨fun _ _ hn hb hm => sharp_upper hn hb hm, ?_⟩
  intro C hC
  by_contra! h
  obtain ⟨ε, -, -, f, hm, hn, hb, hbad⟩ := Peaks.sharp_lower 𝕜 h one_pos
  obtain ⟨T, hd, ha⟩ := hC ε f (fun x _ => hn x) hb (sphereBorel_of_global hm)
  obtain ⟨x, hx, hx'⟩ := hbad T hd
  exact hx'.not_le (ha x hx)

theorem real_optimal : IsLeast (coefficients ℝ) 3 := optimal ℝ
theorem complex_optimal : IsLeast (coefficients ℂ) 3 := optimal ℂ


/-- No countability hypothesis on basis index types is necessary. -/
lemma enumerate {b : ι → Space 𝕜} (hb : Orthonormal 𝕜 b)
    (hc : (Submodule.span 𝕜 (Set.range b))ᗮ = ⊥) : Nonempty (ℕ ≃ ι) := by
  let S := fun n : ℕ => Function.support (fun i => Peaks.weight 𝕜 (delta 𝕜 n) (b i))
  have hs (n : ℕ) : (S n).Countable := by
    have hp := Peaks.pure_normal 𝕜 ((delta_orthonormal 𝕜).1 n)
    have ha := trace_formula hb hc hp.1 hp.2
    simp only [Peaks.pure_q] at ha
    exact ha.summable.countable_support
  haveI : Countable ι := by
    apply Set.countable_univ_iff.mp
    apply (Set.countable_iUnion hs).mono
    intro i _
    by_contra h
    have hzero : b i = 0 := by
      apply (complete_iff _).mp (delta_complete 𝕜)
      intro n
      have h' : i ∉ S n := fun hn => h (Set.mem_iUnion.mpr ⟨n, hn⟩)
      simpa [S, Function.mem_support, Peaks.weight] using h'
    have h1 := hb.1 i
    simp [hzero] at h1
  haveI : Infinite ι := by
    apply not_finite_iff_infinite.mp
    intro hf
    let V := Submodule.span 𝕜 (Set.range b)
    haveI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range b)
    apply infinite_dimensional 𝕜
    apply FiniteDimensional.of_surjective V.subtype
    intro x
    have hmem : x ∈ V := by
      have hh : x ∈ closure (V : Set (Space 𝕜)) := (complete_iff_dense _).mp hc x
      rwa [V.closed_of_finiteDimensional.closure_eq] at hh
    exact ⟨⟨x,hmem⟩,rfl⟩
  letI := Encodable.ofCountable ι
  letI := Denumerable.ofEncodableOfInfinite ι
  exact ⟨(Denumerable.eqv ι).symm⟩

def sequenceMass (𝕜 : Type) [RCLike 𝕜] (f : Space 𝕜 → ℝ) (ε : ℝ) :=
  ∀ b : ℕ → Space 𝕜, Orthonormal 𝕜 b → (Submodule.span 𝕜 (Set.range b))ᗮ = ⊥ →
    ∃ a : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f (b i)) atTop (𝓝 a) ∧ |a - 1| ≤ ε

theorem sequenceMass_iff {f : Space 𝕜 → ℝ} (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) : sequenceMass 𝕜 f ε ↔ BasisMass 𝕜 f ε := by
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro h b hb hc
    obtain ⟨a,ha,he⟩ := h.apply hb hc
    exact ⟨a, (hasSum_iff_tendsto_nat_of_nonneg (fun i => hn _ (hb.1 i)) a).mp ha, he⟩
  intro h I b hb hc
  obtain ⟨e⟩ := enumerate hb hc
  obtain ⟨a,ha,he⟩ := h _ (hb.comp e e.injective)
    (by rw [e.surjective.range_comp]; exact hc)
  have h' : HasSum (fun i => f (b (e i))) a :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun i => hn _ (hb.1 (e i))) a).mpr ha
  exact ⟨a, (e.hasSum_iff (f := fun i => f (b i))).mp h', he⟩

/-- A formulation using only ordinary series and the standard coordinate trace. -/
theorem sequence_endpoint {f : Space 𝕜 → ℝ}
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : sequenceMass 𝕜 f ε) (hm : sphereBorel 𝕜 f) :
    ∃ T : Space 𝕜 →L[𝕜] Space 𝕜, NormalDensity T ∧
      HasSum (fun i => q T (delta 𝕜 i)) 1 ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ ε + 2 * ε / (1 + ε) := by
  have h := (sequenceMass_iff hn).mp hb
  obtain ⟨a, -, ha⟩ := coordinate_mass h
  rcases ((abs_nonneg _).trans ha).eq_or_lt with hzero | hpos
  · subst ε
    obtain ⟨T,ht,he⟩ := sharp_upper hn h hm
    exact ⟨T,ht,coordinate_trace T ht,by simpa using he⟩
  obtain ⟨T,ht,he⟩ := (strict_upper (infinite_dimensional 𝕜) hpos hn h hm).2
  exact ⟨T,ht,coordinate_trace T ht,he⟩

theorem sequence_optimal (𝕜 : Type) [RCLike 𝕜] :
    IsLeast {C : ℝ | ∀ (ε : ℝ) (f : Space 𝕜 → ℝ), (∀ x, ‖x‖ = 1 → 0 ≤ f x) →
      sequenceMass 𝕜 f ε → sphereBorel 𝕜 f →
      ∃ T : Space 𝕜 →L[𝕜] Space 𝕜, NormalDensity T ∧
        ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ C * ε} 3 := by
  refine ⟨fun _ _ hn hb hm => sharp_upper hn ((sequenceMass_iff hn).mp hb) hm, ?_⟩
  intro C hC
  exact (optimal 𝕜).2 (show C ∈ coefficients 𝕜 from
    fun e f hn hb hm => hC e f hn ((sequenceMass_iff hn).mpr hb) hm)

end ProjectiveMomentLifting.SharpDensity
