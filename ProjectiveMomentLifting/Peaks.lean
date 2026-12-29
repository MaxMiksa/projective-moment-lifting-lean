import ProjectiveMomentLifting.SequenceSpace

noncomputable section
namespace ProjectiveMomentLifting.Peaks

open scoped InnerProductSpace Classical
open Density Restriction SequenceSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {v : Fin 2 → H} {t ε : ℝ}

variable (𝕜) in
def axis (v : Fin 2 → H) (t : ℝ) := v 0 + (t : 𝕜) • v 1

variable (𝕜) in
def hit (v : Fin 2 → H) (t : ℝ) (x : H) :=
  x ∈ Submodule.span 𝕜 {axis 𝕜 v t} ∨ x ∈ Submodule.span 𝕜 {axis 𝕜 v (-t)}

variable (𝕜) in
def weight (e x : H) := ‖⟪e, x⟫_𝕜‖ ^ 2

variable (𝕜) in
def cut (v : Fin 2 → H) (t : ℝ) (x : H) :=
  ⟪axis 𝕜 v t, x⟫_𝕜 = 0 ∨ ⟪axis 𝕜 v (-t), x⟫_𝕜 = 0

variable (𝕜) in
def peaks (v : Fin 2 → H) (t ε : ℝ) (x : H) :=
  if hit 𝕜 v t x then 1 + ε
  else if cut 𝕜 v t x then 0
  else (1 + ε) * weight 𝕜 (v 0) x

theorem measurable_peaks (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    (v : Fin 2 → H) (t ε : ℝ) : @Measurable H ℝ (borel H) _ (peaks 𝕜 v t ε) := by
  letI := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  have hw (e : H) : Continuous (weight 𝕜 e) :=
    (continuous_const.inner (𝕜 := 𝕜) continuous_id).norm.pow 2
  have h (s : ℝ) := (Submodule.span 𝕜 {axis 𝕜 v s}).closed_of_finiteDimensional
  have hc (s : ℝ) : IsClosed {x : H | ⟪axis 𝕜 v s, x⟫_𝕜 = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact Measurable.ite (h t |>.union (h (-t))).measurableSet measurable_const
    (Measurable.ite ((hc t).union (hc (-t))).measurableSet
      measurable_const (continuous_const.mul (hw _)).measurable)

theorem nonneg (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    (v : Fin 2 → H) (t : ℝ) (he : 0 ≤ ε) (x : H) : 0 ≤ peaks 𝕜 v t ε x := by
  unfold peaks weight
  split_ifs <;> positivity

theorem phase (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    (v : Fin 2 → H) (t ε : ℝ) {c : 𝕜} (hc : ‖c‖ = 1) (x : H) :
    peaks 𝕜 v t ε (c • x) = peaks 𝕜 v t ε x := by
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have he (S : Submodule 𝕜 H) : c • x ∈ S ↔ x ∈ S := by
    constructor
    · intro h
      simpa [inv_smul_smul₀ hc'] using S.smul_mem c⁻¹ h
    exact S.smul_mem c
  simp only [peaks, hit, cut, weight, he, inner_smul_right, norm_mul, hc, one_mul,
    mul_eq_zero, hc', false_or]

lemma axis_sq (hv : Orthonormal 𝕜 v) (t : ℝ) : ‖axis 𝕜 v t‖ ^ 2 = 1 + t^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
    (v 0) ((t : 𝕜) • v 1) (by rw [inner_smul_right, hv.2 (by decide), mul_zero])
  simpa [axis, sq, norm_smul, RCLike.norm_ofReal, hv.1, abs_mul_abs_self] using h

lemma hit_weight (hv : Orthonormal 𝕜 v) {x : H} (hx : ‖x‖ = 1)
    (h : hit 𝕜 v t x) : weight 𝕜 (v 0) x = 1 / (1 + t^2) := by
  have aux (s : ℝ) (hs : s^2 = t^2) (hm : x ∈ Submodule.span 𝕜 {axis 𝕜 v s}) :
      weight 𝕜 (v 0) x = 1 / (1 + t^2) := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    have hc := congrArg (fun z : ℝ => z^2) hx
    simp only [norm_smul, mul_pow, axis_sq hv, hs, one_pow] at hc
    rw [eq_div_iff (by positivity : 1 + t^2 ≠ 0)]
    simpa [weight, axis, inner_smul_right, inner_add_right, hv.2 (show (0 : Fin 2) ≠ 1 by decide),
      inner_self_eq_norm_sq_to_K, hv.1] using hc
  exact h.elim (aux t rfl) (aux (-t) (neg_sq t))

lemma orthogonal_cut {x y : H} (hx : ‖x‖ = 1) (h : hit 𝕜 v t x) (ho : ⟪x, y⟫_𝕜 = 0) :
    cut 𝕜 v t y := by
  have aux (s : ℝ) (hm : x ∈ Submodule.span 𝕜 {axis 𝕜 v s}) : ⟪axis 𝕜 v s, y⟫_𝕜 = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hn : c ≠ 0 := by
      intro hz
      rw [← hc, hz, zero_smul, norm_zero] at hx
      norm_num at hx
    rw [← hc, inner_smul_left, mul_eq_zero] at ho
    exact ho.resolve_left (by simpa using hn)
  exact Or.imp (aux _) (aux _) h

lemma loss {y : H} (h : cut 𝕜 v t y) :
    weight 𝕜 (v 0) y = t^2 * weight 𝕜 (v 1) y := by
  have aux (s : ℝ) (hs : s^2 = t^2) (hz : ⟪axis 𝕜 v s, y⟫_𝕜 = 0) :
      weight 𝕜 (v 0) y = t^2 * weight 𝕜 (v 1) y := by
    rw [axis, inner_add_left, inner_smul_left, RCLike.conj_ofReal] at hz
    rw [weight, eq_neg_of_add_eq_zero_left hz, norm_neg, norm_mul, mul_pow,
      RCLike.norm_ofReal, sq_abs, hs, weight]
  exact h.elim (aux t rfl) (aux (-t) (neg_sq t))

def pure (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (x : H) :=
  proj 𝕜 (fun _ : Fin 1 => x)

lemma pure_q (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (x y : H) :
    q (pure 𝕜 x) y = weight 𝕜 x y := by simp [pure, q_proj, weight]

variable [CompleteSpace H]

lemma pure_normal (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] {x : H} (hx : ‖x‖ = 1) :
    NormalDensity (pure 𝕜 x) := by
  have ho : Orthonormal 𝕜 (fun _ : Fin 1 => x) :=
    ⟨fun _ => hx, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  exact ⟨positive_proj _, by simpa [pure] using trace_proj ho⟩

theorem mass (hv : Orthonormal 𝕜 v) (he : 0 ≤ ε) (ht : t^2 < 1)
    (hr : (1 + ε) * t^2 = 2 * ε) : BasisMass 𝕜 (peaks 𝕜 v t ε) ε := by
  intro ι b hb hc
  by_cases h : ∃ i, hit 𝕜 v t (b i)
  · obtain ⟨i, hi⟩ := h
    refine ⟨peaks 𝕜 v t ε (b i), hasSum_single i ?_, by simp [peaks, hi, abs_of_nonneg he]⟩
    intro j hj
    have hn : ¬ hit 𝕜 v t (b j) := by
      intro h'
      have hb' := hb.sum_inner_products_le (s := {i,j}) (v 0)
      simp only [Finset.sum_pair hj.symm, hv.1, one_pow, norm_inner_symm (𝕜 := 𝕜) _ (v 0)] at hb'
      change weight 𝕜 (v 0) (b i) + weight 𝕜 (v 0) (b j) ≤ 1 at hb'
      rw [hit_weight hv (hb.1 i) hi, hit_weight hv (hb.1 j) h', ← add_div,
        div_le_iff₀ (by positivity)] at hb'
      linarith
    simp [peaks, hn, orthogonal_cut (hb.1 i) hi (hb.2 hj.symm)]
  push_neg at h
  have hs (j : Fin 2) : HasSum (fun i => weight 𝕜 (v j) (b i)) 1 := by
    have hd := pure_normal 𝕜 (hv.1 j)
    simpa only [pure_q] using trace_formula hb hc hd.1 hd.2
  have hu := (hs 0).mul_left (1 + ε)
  have hl := hu.sub (((hs 1).mul_left (t^2)).mul_left (1 + ε))
  let g := fun i => peaks 𝕜 v t ε (b i)
  have bounds (i : ι) :
      (1 + ε) * weight 𝕜 (v 0) (b i) - (1 + ε) * (t^2 * weight 𝕜 (v 1) (b i)) ≤ g i ∧
      g i ≤ (1 + ε) * weight 𝕜 (v 0) (b i) := by
    simp only [g, peaks, if_neg (h i)]
    split
    · rename_i hi
      rw [loss hi, sub_self]
      unfold weight
      constructor <;> positivity
    · exact ⟨sub_le_self _ (by unfold weight; positivity), le_rfl⟩
  have hg : Summable g := Summable.of_nonneg_of_le (fun i => nonneg 𝕜 v t he (b i))
    (fun i => (bounds i).2) hu.summable
  refine ⟨_, hg.hasSum, abs_le.mpr ?_⟩
  have h₁ := hasSum_le (fun i => (bounds i).1) hl hg.hasSum
  have h₂ := hasSum_le (fun i => (bounds i).2) hg.hasSum hu
  constructor <;> linarith

omit [CompleteSpace H] in
lemma q_pair (T : H →L[𝕜] H) (v : Fin 2 → H) (t : ℝ) :
    q T (axis 𝕜 v t) + q T (axis 𝕜 v (-t)) =
      2 * (q T (v 0) + t^2 * q T (v 1)) := by
  simp only [q, axis, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
  ring

omit [CompleteSpace H] in
lemma peak_test (hv : Orthonormal 𝕜 v) (T : H →L[𝕜] H) (s : ℝ)
    (hs : s^2 = t^2) (hm : s = t ∨ s = -t) {a : ℝ}
    (ha : ∀ x, ‖x‖ = 1 → |peaks 𝕜 v t ε x - q T x| ≤ a) :
    (1 + ε - a) * (1 + t^2) ≤ q T (axis 𝕜 v s) := by
  let y := axis 𝕜 v s
  have hy : ‖y‖ ^ 2 = 1 + t^2 := (axis_sq hv s).trans (by rw [hs])
  have hn : y ≠ 0 := by
    intro hh
    rw [hh, norm_zero] at hy
    nlinarith [sq_nonneg t]
  let x := (↑‖y‖ : 𝕜)⁻¹ • y
  have hx : ‖x‖ = 1 := norm_smul_inv_norm hn
  have hm' : hit 𝕜 v t x := by
    rcases hm with rfl | rfl
    · exact Or.inl (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
    · exact Or.inr (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  have h := (abs_le.mp (ha x hx)).2
  rw [peaks, if_pos hm'] at h
  have hq : q T y = ‖y‖ ^ 2 * q T x := by
    have he : (↑‖y‖ : 𝕜) • x = y :=
      smul_inv_smul₀ (by simp [hn]) _
    calc
      _ = q T ((↑‖y‖ : 𝕜) • x) := congrArg (q T) he.symm
      _ = _ := by
        rw [q, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, q]
        ring
  change _ ≤ q T y
  rw [hq, hy, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem lower (hv : Orthonormal 𝕜 v) (ht : t^2 < 1)
    {T : H →L[𝕜] H} (hd : NormalDensity T) {a : ℝ}
    (ha : ∀ x, ‖x‖ = 1 → |peaks 𝕜 v t ε x - q T x| ≤ a) :
    1 + ε - 1 / (1 + t^2) ≤ a := by
  have h := add_le_add (peak_test hv T t rfl (.inl rfl) ha)
    (peak_test hv T (-t) (neg_sq t) (.inr rfl) ha)
  rw [q_pair] at h
  have htr := hd.2.1 2 v hv
  rw [Fin.sum_univ_two] at htr
  have hp : 0 ≤ q T (v 1) := hd.1.2 _
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  nlinarith

omit [CompleteSpace H] in
theorem upper (hv : Orthonormal 𝕜 v) (he : 0 ≤ ε) (t : ℝ) (x : H) (hx : ‖x‖ = 1) :
    |peaks 𝕜 v t ε x - q (pure 𝕜 (v 0)) x| ≤ 1 + ε - 1 / (1 + t^2) := by
  have hb := hv.sum_inner_products_le (s := Finset.univ) x
  rw [Fin.sum_univ_two, hx, one_pow] at hb
  change weight 𝕜 (v 0) x + weight 𝕜 (v 1) x ≤ 1 at hb
  have hw (i : Fin 2) : 0 ≤ weight 𝕜 (v i) x := sq_nonneg _
  have hd : 1 / (1 + t^2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  rw [pure_q, peaks]
  split
  · rename_i hh
    rw [hit_weight hv hx hh, abs_of_nonneg (by linarith)]
  split
  · rename_i hcut
    have hz := loss hcut
    rw [zero_sub, abs_neg, abs_of_nonneg (hw 0)]
    have hu : 1 / (1 + t^2) ≤ 1 - weight 𝕜 (v 0) x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg t)]
    linarith
  · rw [show (1 + ε) * weight 𝕜 (v 0) x - weight 𝕜 (v 0) x =
        ε * weight 𝕜 (v 0) x by ring, abs_of_nonneg (mul_nonneg he (hw 0))]
    nlinarith [hw 1, mul_nonneg he (hw 1)]

/-- Exact best uniform density error for the two peak rays. -/
theorem exact_error (𝕜 : Type*) [RCLike 𝕜] (he : 0 < ε) (he' : ε < 1) :
    ∃ f : Space 𝕜 → ℝ, @Measurable _ _ (borel (Space 𝕜)) _ f ∧
      (∀ x, 0 ≤ f x) ∧ BasisMass 𝕜 f ε ∧
      ∀ a : ℝ, (∃ T : Space 𝕜 →L[𝕜] Space 𝕜, NormalDensity T ∧
        ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ a) ↔ ε * (1 + 2 / (1 + 3 * ε)) ≤ a := by
  obtain ⟨v, hv⟩ := large_frame (infinite_dimensional 𝕜) 2
  let t := Real.sqrt (2 * ε / (1 + ε))
  have hs : t^2 = 2 * ε / (1 + ε) := Real.sq_sqrt (by positivity)
  have ht : t^2 < 1 := by rw [hs, div_lt_iff₀ (by positivity)]; linarith
  have hr : (1 + ε) * t^2 = 2 * ε := by rw [hs]; field_simp
  have heq : ε * (1 + 2 / (1 + 3 * ε)) = 1 + ε - 1 / (1 + t^2) := by
    rw [hs]
    field_simp
    ring
  refine ⟨_, measurable_peaks 𝕜 v t ε, nonneg 𝕜 v t he.le, mass hv he.le ht hr, fun a => ?_⟩
  rw [heq]
  constructor
  · rintro ⟨T, hd, ha⟩
    exact lower hv ht hd ha
  · exact fun h => ⟨_, pure_normal 𝕜 (hv.1 0), fun x hx => (upper hv he.le t x hx).trans h⟩

/-- Every smaller coefficient fails, even for globally Borel data. -/
theorem sharp_lower (𝕜 : Type*) [RCLike 𝕜] {C δ : ℝ} (hc : C < 3) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∃ f : Space 𝕜 → ℝ,
      @Measurable _ _ (borel (Space 𝕜)) _ f ∧ (∀ x, 0 ≤ f x) ∧ BasisMass 𝕜 f ε ∧
      ∀ T : Space 𝕜 →L[𝕜] Space 𝕜, NormalDensity T →
        ∃ x, ‖x‖ = 1 ∧ C * ε < |f x - q T x| := by
  obtain ⟨e, he, hu⟩ := exists_between (show 0 < min (min δ 1) ((3 - C) / 6) by
    exact lt_min (lt_min hd one_pos) (by linarith))
  obtain ⟨⟨hδ, h1⟩, hC⟩ := And.imp_left lt_min_iff.mp (lt_min_iff.mp hu)
  obtain ⟨f, hm, hn, hb, ha⟩ := exact_error 𝕜 he h1
  refine ⟨e, he, hδ, f, hm, hn, hb, fun T hT => ?_⟩
  by_contra! h
  have hle := (ha _).mp ⟨T, hT, h⟩
  have hlt : C < 1 + 2 / (1 + 3 * e) := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

end ProjectiveMomentLifting.Peaks
