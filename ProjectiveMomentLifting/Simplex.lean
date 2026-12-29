import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Projection of the coordinate basis and the fixed-target simplex bound. -/

noncomputable section
open scoped InnerProductSpace
open Finset Module

namespace ProjectiveMomentLifting.Simplex

variable (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)

abbrev Ambient := EuclideanSpace 𝕜 (Fin (d + 1))

def ones : Ambient 𝕜 d := (WithLp.equiv 2 _).symm (fun _ => 1)

def plane : Submodule 𝕜 (Ambient 𝕜 d) := (𝕜 ∙ ones 𝕜 d)ᗮ

theorem dimension : finrank 𝕜 (plane 𝕜 d) = d := by
  haveI : Fact (finrank 𝕜 (Ambient 𝕜 d) = d + 1) := ⟨by simp [Ambient]⟩
  apply Submodule.finrank_orthogonal_span_singleton
  intro h
  have e := congrArg (fun x : Ambient 𝕜 d => x 0) h
  exact one_ne_zero (show (1 : 𝕜) = 0 from e)

def vertex (i : Fin (d + 1)) : plane 𝕜 d :=
  (plane 𝕜 d).orthogonalProjection (EuclideanSpace.single i 1)

variable {𝕜 d}

theorem analysis_coeff (i : Fin (d + 1)) (x : plane 𝕜 d) :
    ⟪vertex 𝕜 d i, x⟫_𝕜 = x.val i := by
  have h := (plane 𝕜 d).orthogonalProjection_inner_eq_zero
    (EuclideanSpace.single i 1) x.val x.property
  rw [inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem parseval (x : plane 𝕜 d) :
    ∑ i, ⟪vertex 𝕜 d i, x⟫_𝕜 • vertex 𝕜 d i = x := by
  have h := congrArg (plane 𝕜 d).orthogonalProjection
    ((EuclideanSpace.basisFun (Fin (d + 1)) 𝕜).sum_repr x.val)
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    Submodule.orthogonalProjection_mem_subspace_eq_self] at h
  simp_rw [analysis_coeff]
  exact h

variable (𝕜)

theorem vertex_formula (i : Fin (d + 1)) :
    (vertex 𝕜 d i).val = EuclideanSpace.single i 1 - ((d : 𝕜) + 1)⁻¹ • ones 𝕜 d := by
  have hn : (d : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have ho : ⟪ones 𝕜 d, ones 𝕜 d⟫_𝕜 = (d : 𝕜) + 1 := by
    simp [PiLp.inner_apply, ones, RCLike.inner_apply]
  unfold vertex
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · rw [plane, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_smul_right, ho, inv_mul_cancel₀ hn, EuclideanSpace.inner_single_right]
    simp [ones]
  · intro y hy
    rw [sub_sub_cancel, inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy, mul_zero]

theorem gram (i j : Fin (d + 1)) :
    ⟪vertex 𝕜 d i, vertex 𝕜 d j⟫_𝕜 =
      (if i = j then 1 else 0) - ((d : 𝕜) + 1)⁻¹ := by
  rw [analysis_coeff, vertex_formula]
  simp [EuclideanSpace.single_apply, ones]

private theorem self_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (x : E) : ⟪x, x⟫_𝕜 = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [RCLike.ofReal_pow, inner_self_eq_norm_sq_to_K]

theorem norm_sq (i : Fin (d + 1)) :
    ‖vertex 𝕜 d i‖ ^ 2 = (d : ℝ) / (d + 1) := by
  have h := gram 𝕜 i i
  rw [self_sq 𝕜 (vertex 𝕜 d i), if_pos rfl] at h
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [h]
  rw [RCLike.ofReal_div, RCLike.ofReal_add, RCLike.ofReal_natCast, RCLike.ofReal_one]
  have hn : (d : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  field_simp

def Separated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {κ : Type*} (v : κ → E) : Prop :=
  ∀ i j, ⟪v i, v j⟫_𝕜 ≠ 0

theorem gram_ne_zero (hd : 3 ≤ d) (i j : Fin (d + 1)) :
    ⟪vertex 𝕜 d i, vertex 𝕜 d j⟫_𝕜 ≠ 0 := by
  have hn : (d : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  rw [gram]
  split
  · intro h
    have ht := congrArg (fun z : 𝕜 => z * (d + 1)) (sub_eq_zero.mp h)
    simp [hn] at ht
    omega
  · simp [hn]

theorem separated_vertices (hd : 3 ≤ d) : Separated 𝕜 (vertex 𝕜 d) := by
  unfold Separated
  intro i j
  rw [gram 𝕜 i j]
  have h := gram_ne_zero 𝕜 hd i j
  rw [gram 𝕜 i j] at h
  exact h

theorem vertex_ne_zero (hd : 3 ≤ d) (i : Fin (d + 1)) : vertex 𝕜 d i ≠ 0 := by
  intro h
  apply gram_ne_zero 𝕜 hd i i
  rw [h, inner_zero_left (𝕜 := 𝕜) (0 : plane 𝕜 d)]

theorem distinct_rays (hd : 3 ≤ d) {i j : Fin (d + 1)} (hij : i ≠ j) (a : 𝕜) :
    vertex 𝕜 d i ≠ a • vertex 𝕜 d j := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin (d + 1), k ≠ i ∧ k ≠ j := by
    have hc : ({i,j} : Finset _).card < (univ : Finset (Fin (d + 1))).card := by
      simp [hij]
      omega
    obtain ⟨k, _, hk⟩ := exists_mem_not_mem_of_card_lt_card hc
    exact ⟨k, by simpa using hk⟩
  intro he
  have hk : ⟪vertex 𝕜 d k, vertex 𝕜 d i⟫_𝕜 = ⟪vertex 𝕜 d k, vertex 𝕜 d j⟫_𝕜 := by
    rw [gram, gram, if_neg hki, if_neg hkj]
  rw [he, inner_smul_right (vertex 𝕜 d k) (vertex 𝕜 d j) a] at hk
  have ha := mul_right_cancel₀ (gram_ne_zero 𝕜 hd k j) (hk.trans (one_mul _).symm)
  rw [ha, one_smul] at he
  have t := gram 𝕜 i j
  rw [if_neg hij, he, gram, if_pos rfl] at t
  exact one_ne_zero (sub_left_inj.mp t)

theorem energy (x : plane 𝕜 d) :
    ∑ i, ‖⟪vertex 𝕜 d i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin (d + 1)) 𝕜).sum_sq_norm_inner x.val
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul] at h
  simp_rw [analysis_coeff]
  exact h

section Tests
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*}

/-- Energy identity, with no restriction on the index type. -/
def IsParseval (w : ι → E) : Prop :=
  ∀ x : E, HasSum (fun i => ‖⟪w i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2)

theorem trace {w : ι → E} (hw : IsParseval 𝕜 w)
    (b : OrthonormalBasis (Fin d) 𝕜 E) :
    HasSum (fun i => ‖w i‖ ^ 2) (d : ℝ) := by
  have h := hasSum_sum (s := univ) (fun j _ => hw (b j))
  have e (i : ι) : ∑ j, ‖⟪w i, b j⟫_𝕜‖ ^ 2 = ‖w i‖ ^ 2 := by
    simp_rw [norm_inner_symm (𝕜 := 𝕜) (w i)]
    exact b.sum_sq_norm_inner _
  simpa [e] using h

variable {κ : Type*} (v : κ → E)

/-- Submodules are used as ray coordinates. -/
def centers : Set (Submodule 𝕜 E) := Set.range (fun i => 𝕜 ∙ v i)

open scoped Classical in
def test (η : ℝ) (n : ℕ) (p : Submodule 𝕜 E) : ℝ :=
  (1 - η) / n + 2 * η * (centers 𝕜 v).indicator (fun _ => (1 : ℝ)) p

theorem measurable_test [Finite κ] [MeasurableSpace (Submodule 𝕜 E)]
    [MeasurableSingletonClass (Submodule 𝕜 E)] (η : ℝ) (n : ℕ) :
    Measurable (test 𝕜 v η n) := by
  have h : MeasurableSet (centers 𝕜 v) := (Set.finite_range _).measurableSet
  exact measurable_const.add (measurable_const.mul (measurable_const.indicator h))

def value (η : ℝ) (n : ℕ) (x : E) := test 𝕜 v η n (𝕜 ∙ x)

theorem value_smul (η : ℝ) (n : ℕ) (x : E) {a : 𝕜} (ha : a ≠ 0) :
    value 𝕜 v η n (a • x) = value 𝕜 v η n x := by
  unfold value
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]

theorem value_center (η : ℝ) (n : ℕ) (i : κ) :
    value 𝕜 v η n (v i) = (1 - η) / n + 2 * η := by
  have h : (𝕜 ∙ v i) ∈ centers 𝕜 v := ⟨i, rfl⟩
  rw [value, test, Set.indicator_of_mem h, mul_one]

theorem value_bounds {η : ℝ} (hη : 0 < η) (n : ℕ) (x : E) :
    value 𝕜 v η n x ∈ Set.Icc ((1 - η) / n) ((1 - η) / n + 2 * η) := by
  unfold value test
  rw [Set.indicator]
  split <;> constructor <;> linarith



theorem hits_nonorthogonal (hv : Separated 𝕜 v)
    {x y : E} (hx : (𝕜 ∙ x) ∈ centers 𝕜 v) (hy : (𝕜 ∙ y) ∈ centers 𝕜 v) :
    ⟪x, y⟫_𝕜 ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨a, ha⟩ := Submodule.span_singleton_eq_span_singleton.mp hi
  obtain ⟨b, hb⟩ := Submodule.span_singleton_eq_span_singleton.mp hj
  change (a : 𝕜) • v i = x at ha
  change (b : 𝕜) • v j = y at hb
  rw [← ha, ← hb, inner_smul_left, inner_smul_right]
  exact mul_ne_zero ((map_ne_zero _).mpr a.ne_zero) (mul_ne_zero b.ne_zero (hv i j))

def basisSum (η : ℝ) (b : OrthonormalBasis (Fin d) 𝕜 E) : ℝ :=
  ∑ j, value 𝕜 v η d (b j)

theorem basis_endpoints (hd : 3 ≤ d) (hv : Separated 𝕜 v)
    (η : ℝ) (b : OrthonormalBasis (Fin d) 𝕜 E) :
    basisSum 𝕜 v η b = 1 - η ∨ basisSum 𝕜 v η b = 1 + η := by
  classical
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let u := fun j => (centers 𝕜 v).indicator (fun _ => (1 : ℝ)) (𝕜 ∙ b j)
  have e : basisSum 𝕜 v η b = (1 - η) + 2 * η * ∑ j, u j := by
    unfold basisSum value test
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hd', ← mul_sum]
  rw [e]
  by_cases h : ∃ j, (𝕜 ∙ b j) ∈ centers 𝕜 v
  · obtain ⟨j, hj⟩ := h
    have hu : ∑ k, u k = 1 := by
      rw [sum_eq_single j]
      · exact Set.indicator_of_mem hj _
      · intro k _ hkj
        exact Set.indicator_of_not_mem (fun hk =>
          hits_nonorthogonal 𝕜 v hv hk hj (b.inner_eq_zero hkj)) _
      · simp
    right
    rw [hu]
    ring
  · push_neg at h
    have hu : ∑ k, u k = 0 := sum_eq_zero fun k _ => Set.indicator_of_not_mem (h k) _
    left
    rw [hu, mul_zero, add_zero]

def frameSum (η : ℝ) (n : ℕ) (w : ι → E) : ℝ :=
  ∑' i, ‖w i‖ ^ 2 * value 𝕜 v η n (w i)

theorem frame_bounds (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (b : OrthonormalBasis (Fin d) 𝕜 E) {w : ι → E} (hw : IsParseval 𝕜 w) :
    frameSum 𝕜 v η d w ∈ Set.Icc (1 - η) (1 + (2 * d - 1 : ℝ) * η) := by
  have ht := trace 𝕜 hw b
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let L := (1 - η) / d
  let U := L + 2 * η
  let g := fun i => ‖w i‖ ^ 2 * value 𝕜 v η d (w i)
  have hl (i) : ‖w i‖ ^ 2 * L ≤ g i :=
    mul_le_mul_of_nonneg_left (value_bounds 𝕜 v hη d _).1 (sq_nonneg _)
  have hu (i) : g i ≤ ‖w i‖ ^ 2 * U :=
    mul_le_mul_of_nonneg_left (value_bounds 𝕜 v hη d _).2 (sq_nonneg _)
  have hs : Summable g := Summable.of_nonneg_of_le
    (fun i => le_trans (mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr h1)
      (Nat.cast_nonneg d))) (hl i)) hu (ht.mul_right U).summable
  have hL := (ht.mul_right L).summable.tsum_le_tsum hl hs
  have hU := hs.tsum_le_tsum hu (ht.mul_right U).summable
  rw [(ht.mul_right L).tsum_eq] at hL
  rw [(ht.mul_right U).tsum_eq] at hU
  have e : (d : ℝ) * L = 1 - η := mul_div_cancel₀ _ hd'
  change (1 - η) ≤ ∑' i, g i ∧ (∑' i, g i) ≤ _
  rw [show (d : ℝ) * U = 1 + (2 * d - 1 : ℝ) * η by
    unfold U; rw [mul_add, e]; ring] at hU
  exact ⟨e ▸ hL, hU⟩


theorem nonnegative {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (n : ℕ) (x : E) :
    0 ≤ value 𝕜 v η n x :=
  le_trans (div_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg n)) (value_bounds 𝕜 v hη n x).1

/-- On vectors, the support of the indicator is a finite union of punctured lines. -/
theorem measurable_value [Finite κ] [MeasurableSpace E] [BorelSpace E]
    (hv : ∀ i, v i ≠ 0) (η : ℝ) (n : ℕ) : Measurable (value 𝕜 v η n) := by
  classical
  let S : Set E := {x | (𝕜 ∙ x) ∈ centers 𝕜 v}
  have hs : S = (⋃ i, (↑(𝕜 ∙ v i) : Set E)) \ {0} := by
    ext x
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨a, ha⟩ := Submodule.span_singleton_eq_span_singleton.mp hi
      change (a : 𝕜) • v i = x at ha
      subst x
      exact ⟨Set.mem_iUnion.mpr ⟨i, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩,
        smul_ne_zero a.ne_zero (hv i)⟩
    · rintro ⟨hx, hx0⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hi
      have hne : a ≠ 0 := by
        intro h
        rw [h, zero_smul] at ha
        exact hx0 ha.symm
      exact ⟨i, by rw [← ha, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hne)]⟩
  have hm : MeasurableSet S := by
    rw [hs]
    exact (isClosed_iUnion_of_finite fun i =>
      (𝕜 ∙ v i).closed_of_finiteDimensional).measurableSet.diff (measurableSet_singleton _)
  have e : value 𝕜 v η n = fun x =>
      (1 - η) / n + 2 * η * S.indicator (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases hx : (𝕜 ∙ x) ∈ centers 𝕜 v
    · rw [value, test, Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ S from hx)]
    · rw [value, test, Set.indicator_of_not_mem hx, Set.indicator_of_not_mem (show x ∉ S from hx)]
  rw [e]
  exact measurable_const.add (measurable_const.mul (measurable_const.indicator hm))

end Tests

def basis (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    OrthonormalBasis (Fin d) 𝕜 (plane 𝕜 d) :=
  (stdOrthonormalBasis 𝕜 (plane 𝕜 d)).reindex (finCongr (dimension 𝕜 d))

theorem vertex_parseval : IsParseval 𝕜 (vertex 𝕜 d) := by
  intro x
  exact (energy 𝕜 x) ▸ hasSum_fintype (fun i => ‖⟪vertex 𝕜 d i, x⟫_𝕜‖ ^ 2)

theorem simplex_sum (hd : 3 ≤ d) (η : ℝ) :
    frameSum 𝕜 (vertex 𝕜 d) η d (vertex 𝕜 d) = 1 + (2 * d - 1 : ℝ) * η := by
  have ht := trace 𝕜 (vertex_parseval 𝕜) (basis 𝕜 d)
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold frameSum
  simp_rw [value_center]
  rw [(ht.mul_right _).tsum_eq, mul_add, mul_div_cancel₀ _ hn]
  ring

def basisErrors (d : ℕ) (η : ℝ) : Set ℝ :=
  Set.range fun b : OrthonormalBasis (Fin d) 𝕜 (plane 𝕜 d) =>
    |basisSum 𝕜 (vertex 𝕜 d) η b - 1|

def frameErrors (d : ℕ) (η : ℝ) : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Countable ι) (w : ι → plane 𝕜 d), IsParseval 𝕜 w ∧
    |frameSum 𝕜 (vertex 𝕜 d) η d w - 1| = r}

theorem basis_max (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    IsGreatest (basisErrors 𝕜 d η) η := by
  have e (b : OrthonormalBasis (Fin d) 𝕜 (plane 𝕜 d)) :
      |basisSum 𝕜 (vertex 𝕜 d) η b - 1| = η := by
    rcases basis_endpoints 𝕜 (vertex 𝕜 d) hd (separated_vertices 𝕜 hd) η b with h | h
    · rw [h, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hη]
    · rw [h, add_sub_cancel_left, abs_of_pos hη]
  refine ⟨⟨basis 𝕜 d, e _⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact (e b).le

theorem frame_max (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) :
    IsGreatest (frameErrors 𝕜 d η) ((2 * d - 1 : ℝ) * η) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hle : η ≤ (2 * d - 1 : ℝ) * η := by nlinarith
  constructor
  · refine ⟨Fin (d + 1), inferInstance, vertex 𝕜 d, vertex_parseval 𝕜, ?_⟩
    rw [simplex_sum 𝕜 hd, add_sub_cancel_left, abs_of_pos (hη.trans_le hle)]
  · rintro _ ⟨ι, _, w, hw, rfl⟩
    obtain ⟨hl, hu⟩ := frame_bounds 𝕜 (vertex 𝕜 d) hd hη h1 (basis 𝕜 d) hw
    rw [abs_le]
    constructor <;> linarith

theorem fixed_ratio (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) :
    sSup (frameErrors 𝕜 d η) / sSup (basisErrors 𝕜 d η) = 2 * d - 1 := by
  rw [(frame_max 𝕜 hd hη h1).csSup_eq, (basis_max 𝕜 hd hη).csSup_eq,
    mul_div_cancel_right₀ _ hη.ne']

private theorem normalized_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (x y : E) (he : ‖y‖ ^ 2 = ‖x‖ ^ 2) :
    ⟪(‖x‖ : 𝕜)⁻¹ • x, (‖y‖ : 𝕜)⁻¹ • y⟫_𝕜 =
      ((‖x‖ ^ 2 : ℝ) : 𝕜)⁻¹ * ⟪x, y⟫_𝕜 := by
  have h := (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp he
  rw [inner_smul_left, inner_smul_right, h, map_inv₀, RCLike.conj_ofReal, ← mul_assoc,
    ← mul_inv, ← pow_two, RCLike.ofReal_pow]

theorem normalized_gram (hd : 3 ≤ d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⟪(‖vertex 𝕜 d i‖ : 𝕜)⁻¹ • vertex 𝕜 d i,
      (‖vertex 𝕜 d j‖ : 𝕜)⁻¹ • vertex 𝕜 d j⟫_𝕜 = -1 / (d : 𝕜) := by
  have hn : (d : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hd' : (d : 𝕜) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [normalized_inner 𝕜 (vertex 𝕜 d i) (vertex 𝕜 d j)
    ((norm_sq 𝕜 j).trans (norm_sq 𝕜 i).symm), gram, if_neg hij, norm_sq, RCLike.ofReal_div, RCLike.ofReal_add,
    RCLike.ofReal_natCast, RCLike.ofReal_one]
  field_simp
  ring

theorem normalized_unit (hd : 3 ≤ d) (i : Fin (d + 1)) :
    ‖(‖vertex 𝕜 d i‖ : 𝕜)⁻¹ • vertex 𝕜 d i‖ = 1 :=
  norm_smul_inv_norm (vertex_ne_zero 𝕜 hd i)

theorem equal_norm (i j : Fin (d + 1)) :
    ‖vertex 𝕜 d i‖ = ‖vertex 𝕜 d j‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((norm_sq 𝕜 i).trans (norm_sq 𝕜 j).symm)

theorem ray_injective (hd : 3 ≤ d) :
    Function.Injective (fun i => 𝕜 ∙ vertex 𝕜 d i) := by
  intro i j hij
  obtain ⟨a, ha⟩ := Submodule.span_singleton_eq_span_singleton.mp hij.symm
  by_contra hn
  exact distinct_rays 𝕜 hd hn a ha.symm

theorem borel_witness (hd : 3 ≤ d) (η : ℝ) :
    @Measurable (plane 𝕜 d) ℝ (borel (plane 𝕜 d)) _
      (value 𝕜 (vertex 𝕜 d) η d) := by
  letI := borel (plane 𝕜 d)
  haveI : BorelSpace (plane 𝕜 d) := ⟨rfl⟩
  exact measurable_value 𝕜 (vertex 𝕜 d) (vertex_ne_zero 𝕜 hd) η d

end ProjectiveMomentLifting.Simplex
