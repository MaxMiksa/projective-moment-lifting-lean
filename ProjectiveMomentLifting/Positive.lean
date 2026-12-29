import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory
namespace ProjectiveMomentLifting.Positive

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

def quad (A : E →L[𝕜] E) (x : E) : ℝ := RCLike.re ⟪A x, x⟫

theorem quad_right (A : E →L[𝕜] E) (x : E) : quad A x = RCLike.re ⟪x, A x⟫ :=
  inner_re_symm _ _

def diagonal (u : ι → E) (p : ι → ℝ) : E →L[𝕜] E :=
  ∑ i, (p i : 𝕜) • (innerSL 𝕜 (u i)).smulRight (u i)

theorem diagonal_apply (u : ι → E) (p : ι → ℝ) (x : E) :
    diagonal (𝕜 := 𝕜) u p x = ∑ i, ((p i : 𝕜) * ⟪u i, x⟫) • u i := by
  simp [diagonal, ContinuousLinearMap.sum_apply, smul_smul]

theorem quad_diagonal (u : ι → E) (p : ι → ℝ) (x : E) :
    quad (diagonal (𝕜 := 𝕜) u p) x = ∑ i, p i * ‖⟪u i, x⟫‖ ^ 2 := by
  rw [quad_right, diagonal_apply, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, mul_assoc, RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm,
    norm_mul, norm_inner_symm (𝕜 := 𝕜) x (u i), pow_two]

theorem diagonal_symmetric (u : ι → E) (p : ι → ℝ) :
    (diagonal (𝕜 := 𝕜) u p).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪diagonal (𝕜 := 𝕜) u p x, y⟫ = ⟪x, diagonal (𝕜 := 𝕜) u p y⟫
  rw [diagonal_apply, diagonal_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, map_mul, RCLike.conj_ofReal, inner_conj_symm]
  ring

theorem diagonal_positive [CompleteSpace E] (u : ι → E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (diagonal (𝕜 := 𝕜) u p).IsPositive := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (diagonal_symmetric u p), ?_⟩
  intro x
  change 0 ≤ quad (diagonal (𝕜 := 𝕜) u p) x
  rw [quad_diagonal]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))

theorem diagonal_entry {u : ι → E} (hu : Orthonormal 𝕜 u) (p : ι → ℝ) (j : ι) :
    quad (diagonal (𝕜 := 𝕜) u p) (u j) = p j := by
  classical
  simp [quad_diagonal, orthonormal_iff_ite.mp hu, apply_ite norm]

theorem diagonal_trace {u : ι → E} (hu : Orthonormal 𝕜 u) (p : ι → ℝ) :
    ∑ j, quad (diagonal (𝕜 := 𝕜) u p) (u j) = ∑ i, p i := by
  simp_rw [diagonal_entry hu]

theorem finite_trace_le {u : ι → E} (hu : Orthonormal 𝕜 u)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {J : Type*} {w : J → E}
    (hw : Orthonormal 𝕜 w) (s : Finset J) :
    ∑ j ∈ s, quad (diagonal (𝕜 := 𝕜) u p) (w j) ≤ ∑ i, p i := by
  simp_rw [quad_diagonal]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  have h := hw.sum_inner_products_le (s := s) (u i)
  rw [hu.1 i, one_pow] at h
  simp_rw [norm_inner_symm (𝕜 := 𝕜) (u i)]
  exact mul_le_of_le_one_right (hp i) h


theorem spectral_diagonal [FiniteDimensional 𝕜 E] {A : E →L[𝕜] E}
    (hA : A.toLinearMap.IsSymmetric) :
    ∃ u : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      A = diagonal u (fun i => quad A (u i)) := by
  let u := hA.eigenvectorBasis rfl
  let p := hA.eigenvalues rfl
  have he : ∀ i, A (u i) = (p i : 𝕜) • u i := hA.apply_eigenvectorBasis rfl
  have hd : A = diagonal u p := by
    ext x
    calc
      A x = A (∑ i, u.repr x i • u i) := by rw [u.sum_repr]
      _ = diagonal (𝕜 := 𝕜) u p x := by
        rw [map_sum, diagonal_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, he, smul_smul, mul_comm, u.repr_apply_apply]
  refine ⟨u, ?_⟩
  rw [hd]
  simp_rw [diagonal_entry u.orthonormal]

theorem diagonal_comparison (u : OrthonormalBasis ι 𝕜 E) {p q : ι → ℝ} {r : ℝ}
    (h : ∀ i, |p i - q i| ≤ r) {x : E} (hx : ‖x‖ = 1) :
    |quad (diagonal (𝕜 := 𝕜) u p) x - quad (diagonal (𝕜 := 𝕜) u q) x| ≤ r := by
  rw [quad_diagonal, quad_diagonal, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, r * ‖⟪u i, x⟫‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖⟪u i, x⟫‖)]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
    _ = r := by rw [← Finset.mul_sum, u.sum_sq_norm_inner, hx, one_pow, mul_one]

/-- Replacement uses values of the input, without trace normalization. -/
theorem replace_on_basis (u : OrthonormalBasis ι 𝕜 E) {A : E →L[𝕜] E}
    (hA : A = diagonal u (fun i => quad A (u i))) {f : E → ℝ} {v ε : ℝ}
    (h : ∀ x, ‖x‖ = 1 → |f x - quad A x| ≤ v * ε)
    {x : E} (hx : ‖x‖ = 1) :
    |f x - quad (diagonal (𝕜 := 𝕜) u (fun i => f (u i))) x| ≤ 2 * v * ε := by
  have hi := diagonal_comparison u (p := fun i => f (u i))
    (q := fun i => quad A (u i)) (fun i => h _ (u.norm_eq_one i)) hx
  rw [← hA] at hi
  have h₁ := abs_le.mp (h x hx)
  have h₂ := abs_le.mp hi
  apply abs_le.mpr
  constructor <;> linarith


section Averaging

variable {P Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

def Frames (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (ι : Type*) [Fintype ι]
    (f : E → ℝ) (c ε : ℝ) : Prop :=
  ∀ u : ι → E, Orthonormal 𝕜 u → |(∑ i, f (u i)) - c| ≤ ε

def average (ν : Measure Ω) (f : E → ℝ) (lift : P → Ω → E) (a : P) : ℝ :=
  ∫ ω, f (lift a ω) ∂ν

open scoped Classical in
def pin (g : P → ℝ) (a : P) (t : ℝ) (b : P) : ℝ :=
  if b = a then t else g b

@[simp] theorem pin_self (g : P → ℝ) (a : P) (t : ℝ) : pin g a t a = t := by
  simp [pin]

theorem pin_measurable [MeasurableSpace P] [MeasurableSingletonClass P]
    {g : P → ℝ} (hg : Measurable g) (a : P) (t : ℝ) : Measurable (pin g a t) := by
  classical
  exact Measurable.ite (measurableSet_singleton a) measurable_const hg

theorem pin_integral [MeasurableSpace P] (μ : Measure P) [NoAtoms μ]
    (g : P → ℝ) (a : P) (t : ℝ) (K : P → ℝ) :
    (∫ b, K b * pin g a t b ∂μ) = ∫ b, K b * g b ∂μ := by
  apply integral_congr_ae
  have hn : ∀ᵐ b ∂μ, b ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with b hb
  simp [pin, hb]

theorem mean_bounds {h : Ω → ℝ} (hh : Integrable h ν) {c ε : ℝ}
    (hb : ∀ ω, |h ω - c| ≤ ε) : |(∫ ω, h ω ∂ν) - c| ≤ ε := by
  have hl := integral_mono (integrable_const (μ := ν) (c - ε)) hh
    (fun ω => show c - ε ≤ h ω by linarith [(abs_le.mp (hb ω)).1])
  have hr := integral_mono hh (integrable_const (μ := ν) (c + ε))
    (fun ω => show h ω ≤ c + ε by linarith [(abs_le.mp (hb ω)).2])
  simp [Measure.real] at hl hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The columns may share one random parameter; independence is unnecessary. -/
theorem average_frames {ray : E → P} {lift : P → Ω → E} {f : E → ℝ} {c ε : ℝ}
    (hf : Frames 𝕜 ι f c ε)
    (hs : ∀ y, ‖y‖ = 1 → ∀ ω, ‖lift (ray y) ω‖ = 1 ∧
      ∃ z : 𝕜, lift (ray y) ω = z • y)
    (hi : ∀ a, Integrable (fun ω => f (lift a ω)) ν) :
    Frames 𝕜 ι (fun y => average ν f lift (ray y)) c ε := by
  intro u hu
  let F : ι → Ω → ℝ := fun i ω => f (lift (ray (u i)) ω)
  have hF : ∀ i ∈ Finset.univ, Integrable (F i) ν := fun i _ => hi _
  change |(∑ i, ∫ ω, F i ω ∂ν) - c| ≤ ε
  rw [← integral_finset_sum _ hF]
  apply mean_bounds (integrable_finset_sum _ hF)
  intro ω
  apply hf (fun i => lift (ray (u i)) ω)
  refine ⟨fun i => (hs _ (hu.1 i) ω).1, ?_⟩
  intro i j hij
  obtain ⟨z, hz⟩ := (hs _ (hu.1 i) ω).2
  obtain ⟨w, hw⟩ := (hs _ (hu.1 j) ω).2
  dsimp only
  rw [hz, hw, inner_smul_left, inner_smul_right, hu.2 hij, mul_zero, mul_zero]


theorem pinned_frames {ray : E → P} {lift : P → Ω → E} {f : E → ℝ} {c ε : ℝ}
    (hf : Frames 𝕜 ι f c ε)
    (hr : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ray y = ray x → ∃ z : 𝕜, x = z • y)
    (hs : ∀ y, ‖y‖ = 1 → ∀ ω, ‖lift (ray y) ω‖ = 1 ∧
      ∃ z : 𝕜, lift (ray y) ω = z • y)
    (hi : ∀ a, Integrable (fun ω => f (lift a ω)) ν) {x : E} (hx : ‖x‖ = 1) :
    Frames 𝕜 ι (fun y => pin (average ν f lift) (ray x) (f x) (ray y)) c ε := by
  classical
  let L : P → Ω → E := fun a ω => if a = ray x then x else lift a ω
  have he : pin (average ν f lift) (ray x) (f x) = average ν f L := by
    funext a
    by_cases ha : a = ray x <;> simp [pin, average, L, ha, Measure.real]
  rw [he]
  apply average_frames hf
  · intro y hy ω
    by_cases h : ray y = ray x
    · simpa only [L, if_pos h] using And.intro hx (hr x y hx hy h)
    · simpa only [L, if_neg h] using hs y hy ω
  · intro a
    by_cases h : a = ray x
    · simp only [L, if_pos h]
      exact integrable_const _
    · simpa only [L, if_neg h] using hi a

/-- A projection estimate for measurable bounded ray data is applied separately
at each pinned value. The representing operator does not depend on the pin. -/
theorem common_projection [MeasurableSpace P] [MeasurableSingletonClass P]
    {μ : Measure P} [NoAtoms μ] {K : E → P → ℝ} {ray : E → P}
    {g : P → ℝ} {f : E → ℝ} {c ε v : ℝ} {A : E →L[𝕜] E}
    (hg : Measurable g) (hb : ∃ M, ∀ a, |g a| ≤ M)
    (hp : ∀ x, ‖x‖ = 1 → Frames 𝕜 ι (fun y => pin g (ray x) (f x) (ray y)) c ε)
    (hK : ∀ h : P → ℝ, Measurable h → (∃ M, ∀ a, |h a| ≤ M) →
      Frames 𝕜 ι (fun y => h (ray y)) c ε →
      ∀ x, ‖x‖ = 1 → |h (ray x) - ∫ a, K x a * h a ∂μ| ≤ v * ε)
    (hA : ∀ x, ‖x‖ = 1 → quad A x = ∫ a, K x a * g a ∂μ) :
    ∀ x, ‖x‖ = 1 → |f x - quad A x| ≤ v * ε := by
  intro x hx
  obtain ⟨M, hM⟩ := hb
  have hbound : ∃ B, ∀ a, |pin g (ray x) (f x) a| ≤ B := by
    refine ⟨max M |f x|, fun a => ?_⟩
    unfold pin
    split
    · exact le_max_right _ _
    · exact (hM a).trans (le_max_left _ _)
  have h := hK _ (pin_measurable hg _ _) hbound (hp x hx) x hx
  rw [pin_self, pin_integral, ← hA x hx] at h
  exact h

end Averaging


section Local

local notation "N" => Fin (Module.finrank 𝕜 E)

def TraceCeiling (B : E →L[𝕜] E) (b : ℝ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → E), Orthonormal 𝕜 w → ∑ j, quad B (w j) ≤ b

theorem ceiling_of_diagonal {u : ι → E} (hu : Orthonormal 𝕜 u)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {b : ℝ} (hb : ∑ i, p i ≤ b) :
    TraceCeiling (diagonal (𝕜 := 𝕜) u p) b := by
  intro n w hw
  exact (finite_trace_le hu hp hw Finset.univ).trans hb

theorem original_positive [FiniteDimensional 𝕜 E] [CompleteSpace E] {f : E → ℝ} {c ε v : ℝ}
    (hf : Frames 𝕜 N f c ε) (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hc : c ≤ 1) {A : E →L[𝕜] E} (ha : A.toLinearMap.IsSymmetric)
    (he : ∀ x, ‖x‖ = 1 → |f x - quad A x| ≤ v * ε) :
    ∃ u : OrthonormalBasis N 𝕜 E, ∃ B : E →L[𝕜] E,
      A = diagonal u (fun i => quad A (u i)) ∧
      B = diagonal u (fun i => f (u i)) ∧ B.IsPositive ∧
      (∑ i, quad B (u i)) = ∑ i, f (u i) ∧
      (∑ i, quad B (u i)) ≤ c + ε ∧ TraceCeiling B (1 + ε) ∧
      ∀ x, ‖x‖ = 1 → |f x - quad B x| ≤ 2 * v * ε := by
  obtain ⟨u, hu⟩ := spectral_diagonal ha
  let p := fun i => f (u i)
  have hp : ∀ i, 0 ≤ p i := fun i => hn _ (u.norm_eq_one i)
  have ht : ∑ i, p i ≤ c + ε := by
    have h := (abs_le.mp (hf u u.orthonormal)).2
    dsimp [p]
    linarith
  refine ⟨u, diagonal u p, hu, rfl, diagonal_positive u hp, diagonal_trace u.orthonormal p,
    ?_, ceiling_of_diagonal u.orthonormal hp (ht.trans (by linarith)), ?_⟩
  · rw [diagonal_trace u.orthonormal]
    exact ht
  · exact fun _ hx => replace_on_basis u hu he hx

end Local

/-- Direct normalization to any nonnegative target, including zero input mass. -/
theorem normalize [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {c ε : ℝ} (hc : 0 ≤ c) (ht : |(∑ i, p i) - c| ≤ ε) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = c ∧ ∀ i, |q i - p i| ≤ ε := by
  let t := ∑ i, p i
  have hl (i : ι) : p i ≤ t :=
    Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)
  by_cases h : 0 < t
  · refine ⟨fun i => p i / t * c, fun i => mul_nonneg (div_nonneg (hp i) h.le) hc, ?_, ?_⟩
    · rw [← Finset.sum_mul, ← Finset.sum_div]
      change t / t * c = c
      rw [div_self h.ne', one_mul]
    · intro i
      have he : p i / t * c - p i = p i / t * (c - t) := by
        rw [mul_sub, div_mul_cancel₀ _ h.ne']
      rw [he, abs_mul, abs_of_nonneg (div_nonneg (hp i) h.le), abs_sub_comm c]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one h).mpr (hl i))).trans ht
  · have hz (i : ι) : p i = 0 := le_antisymm ((hl i).trans (le_of_not_gt h)) (hp i)
    have hcε : c ≤ ε := by simpa [hz, abs_of_nonneg hc] using ht
    have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hd' : (0 : ℝ) < Fintype.card ι := by linarith
    refine ⟨fun _ => c / Fintype.card ι, fun _ => div_nonneg hc hd'.le, ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne']
    · intro i
      rw [hz i, sub_zero, abs_of_nonneg (div_nonneg hc hd'.le)]
      exact (div_le_self hc hd).trans hcε


/-- Embedding the eigenvectors implements extension by zero, without choosing
a basis for the orthogonal complement. -/
theorem ambient_positive [CompleteSpace E] (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V]
    {f : E → ℝ} {ε v c : ℝ}
    (hf : Frames 𝕜 (Fin (Module.finrank 𝕜 V)) (fun x : V => f x) c ε)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hc : c ≤ 1)
    {A : V →L[𝕜] V} (ha : A.toLinearMap.IsSymmetric)
    (he : ∀ x : V, ‖x‖ = 1 → |f x - quad A x| ≤ v * ε) :
    ∃ B : E →L[𝕜] E, B.IsPositive ∧ TraceCeiling B (1 + ε) ∧
      ∀ x ∈ V, ‖x‖ = 1 → |f x - quad B x| ≤ 2 * v * ε := by
  obtain ⟨u, hu⟩ := spectral_diagonal ha
  let w : Fin (Module.finrank 𝕜 V) → E := fun i => u i
  let p := fun i => f (w i)
  have hw : Orthonormal 𝕜 w := ⟨fun i => u.norm_eq_one i,
    fun _ _ hij => u.orthonormal.2 hij⟩
  have hp : ∀ i, 0 ≤ p i := fun i => hn _ (hw.1 i)
  have ht : ∑ i, p i ≤ 1 + ε := by
    have h : (∑ i, p i) - c ≤ ε := (abs_le.mp (hf u u.orthonormal)).2
    linarith
  refine ⟨diagonal w p, diagonal_positive w hp, ceiling_of_diagonal hw hp ht, ?_⟩
  intro x hx hnorm
  have h := replace_on_basis u hu (f := fun y : V => f y) he (x := ⟨x, hx⟩) hnorm
  rw [quad_diagonal] at h ⊢
  exact h

theorem localApprox [CompleteSpace E] {f : E → ℝ} {ε v : ℝ}
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hlocal : ∀ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) →
      ∃ V : Submodule 𝕜 E, ∃ _ : FiniteDimensional 𝕜 V, (∀ x ∈ s, x ∈ V) ∧
        ∃ c : ℝ, c ≤ 1 ∧ Frames 𝕜 (Fin (Module.finrank 𝕜 V)) (fun x : V => f x) c ε ∧
        ∃ A : V →L[𝕜] V, A.toLinearMap.IsSymmetric ∧
          ∀ x : V, ‖x‖ = 1 → |f x - quad A x| ≤ v * ε) :
    ∀ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) →
      ∃ B : E →L[𝕜] E, B.IsPositive ∧ TraceCeiling B (1 + ε) ∧
        ∀ x ∈ s, |f x - quad B x| ≤ 2 * v * ε := by
  intro s hs
  obtain ⟨V, hV, hsub, c, hc, hf, A, ha, he⟩ := hlocal s hs
  obtain ⟨B, hB, ht, herr⟩ := ambient_positive V hf hn hc ha he
  exact ⟨B, hB, ht, fun x hx => herr x (hsub x hx) (hs x hx)⟩


theorem enlarge (hinf : ¬ FiniteDimensional 𝕜 E)
    (W : Submodule 𝕜 E) [FiniteDimensional 𝕜 W] (n : ℕ) :
    ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ W ≤ V ∧
      Module.finrank 𝕜 V = Module.finrank 𝕜 W + n := by
  induction n with
  | zero => exact ⟨W, inferInstance, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨U, hU, hWU, hd⟩ := ih
    have hex : ∃ x : E, x ∉ U := by
      by_contra h
      apply hinf
      apply Module.Finite.of_surjective U.subtype
      intro x
      exact ⟨⟨x, by by_contra hx; exact h ⟨x, hx⟩⟩, rfl⟩
    obtain ⟨x, hx⟩ := hex
    have hx0 : x ≠ 0 := fun he => hx (he.symm ▸ U.zero_mem)
    let L := Submodule.span 𝕜 ({x} : Set E)
    have hdis : Disjoint U L := Submodule.disjoint_span_singleton_of_not_mem hx
    have he := U.finrank_sup_add_finrank_inf_eq L
    have hl : Module.finrank 𝕜 L = 1 := finrank_span_singleton hx0
    rw [hdis.eq_bot, finrank_bot, add_zero, hd, hl] at he
    exact ⟨U ⊔ L, inferInstance, hWU.trans le_sup_left, he⟩

theorem cofinal (hinf : ¬ FiniteDimensional 𝕜 E) (s : Finset E) :
    ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ (∀ x ∈ s, x ∈ V) ∧
      7 ≤ Module.finrank 𝕜 V ∧ Module.finrank 𝕜 V % 6 = 1 := by
  let W := Submodule.span 𝕜 (s : Set E)
  obtain ⟨V, hV, hsub, hd⟩ := enlarge hinf W (5 * Module.finrank 𝕜 W + 7)
  refine ⟨V, hV, fun x hx => hsub (Submodule.subset_span hx), ?_, ?_⟩ <;> omega


section Target

variable [FiniteDimensional 𝕜 E] [CompleteSpace E]
local notation "N" => Fin (Module.finrank 𝕜 E)

theorem normalized_positive [Nonempty N] {f : E → ℝ} {c ε k : ℝ}
    (hf : Frames 𝕜 N f c ε) (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hc : 0 ≤ c) {A : E →L[𝕜] E} (ha : A.toLinearMap.IsSymmetric)
    (he : ∀ x, ‖x‖ = 1 → |f x - quad A x| ≤ k * ε) :
    ∃ B : E →L[𝕜] E, B.IsPositive ∧ TraceCeiling B c ∧
      (∃ u : OrthonormalBasis N 𝕜 E, (∑ i, quad B (u i)) = c) ∧
      ∀ x, ‖x‖ = 1 → |f x - quad B x| ≤ (2 * k + 1) * ε := by
  obtain ⟨u, hu⟩ := spectral_diagonal ha
  obtain ⟨q, hq, ht, herr⟩ := normalize (fun i => hn _ (u.norm_eq_one i)) hc (hf u u.orthonormal)
  refine ⟨diagonal u q, diagonal_positive u hq, ceiling_of_diagonal u.orthonormal hq ht.le,
    ⟨u, (diagonal_trace u.orthonormal q).trans ht⟩, ?_⟩
  intro x hx
  have h₁ := abs_le.mp (replace_on_basis u hu he hx)
  have h₂ := abs_le.mp (diagonal_comparison u herr hx)
  apply abs_le.mpr
  constructor <;> linarith

end Target

theorem cofinal_localApprox [CompleteSpace E] (hinf : ¬ FiniteDimensional 𝕜 E)
    {f : E → ℝ} {ε v : ℝ} (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hlocal : ∀ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V →
      7 ≤ Module.finrank 𝕜 V → Module.finrank 𝕜 V % 6 = 1 →
      ∃ c : ℝ, c ≤ 1 ∧ Frames 𝕜 (Fin (Module.finrank 𝕜 V)) (fun x : V => f x) c ε ∧
        ∃ A : V →L[𝕜] V, A.toLinearMap.IsSymmetric ∧
          ∀ x : V, ‖x‖ = 1 → |f x - quad A x| ≤ v * ε) :
    ∀ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) →
      ∃ B : E →L[𝕜] E, B.IsPositive ∧ TraceCeiling B (1 + ε) ∧
        ∀ x ∈ s, |f x - quad B x| ≤ 2 * v * ε := by
  apply localApprox hn
  intro s _
  obtain ⟨V, hV, hs, hd, hm⟩ := cofinal hinf s
  exact ⟨V, hV, hs, hlocal V hV hd hm⟩

theorem basis_through [FiniteDimensional 𝕜 E] (hd : Module.finrank 𝕜 E = Fintype.card ι)
    (i : ι) {x : E} (hx : ‖x‖ = 1) :
    ∃ u : OrthonormalBasis ι 𝕜 E, u i = x := by
  have h : Orthonormal 𝕜 (({i} : Set ι).restrict (fun _ => x)) := by
    refine ⟨fun _ => hx, fun j k hjk => ?_⟩
    exact (hjk (Subsingleton.elim j k)).elim
  obtain ⟨u, hu⟩ := h.exists_orthonormalBasis_extension_of_card_eq hd
  exact ⟨u, hu i rfl⟩

theorem frame_point_le [FiniteDimensional 𝕜 E] [Nonempty ι]
    (hd : Module.finrank 𝕜 E = Fintype.card ι)
    {f : E → ℝ} {c ε : ℝ} (hf : Frames 𝕜 ι f c ε)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x) {x : E} (hx : ‖x‖ = 1) :
    f x ≤ c + ε := by
  let i := Classical.arbitrary ι
  obtain ⟨u, hu⟩ := basis_through hd i hx
  have ht := (abs_le.mp (hf u u.orthonormal)).2
  have hi : f (u i) ≤ ∑ j, f (u j) := Finset.single_le_sum
    (f := fun j => f (u j)) (fun j _ => hn _ (u.norm_eq_one j)) (Finset.mem_univ i)
  rw [hu] at hi
  linarith


theorem pin_gap [FiniteDimensional 𝕜 E] [Nonempty ι]
    {P : Type*} {ray : E → P} {g : P → ℝ} {c ε t : ℝ}
    (hd : Module.finrank 𝕜 E = Fintype.card ι)
    (hr : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ray y = ray x → ∃ z : 𝕜, x = z • y)
    (hg : Frames 𝕜 ι (fun y => g (ray y)) c ε)
    {x : E} (hx : ‖x‖ = 1)
    (hp : Frames 𝕜 ι (fun y => pin g (ray x) t (ray y)) c ε) :
    |t - g (ray x)| ≤ 2 * ε := by
  classical
  let i := Classical.arbitrary ι
  obtain ⟨u, hu⟩ := basis_through hd i hx
  have hi : ∀ j, j ≠ i → ray (u j) ≠ ray x := by
    intro j hj h
    obtain ⟨z, hz⟩ := hr x _ hx (u.norm_eq_one j) h
    have he : ⟪u j, u i⟫ = 0 := u.orthonormal.2 hj
    rw [hu, hz, inner_smul_right, inner_self_eq_norm_sq_to_K, u.norm_eq_one] at he
    have hz0 : z = 0 := by simpa using he
    simp [hz, hz0] at hx
  have hdif : (∑ j, pin g (ray x) t (ray (u j))) - (∑ j, g (ray (u j))) =
      t - g (ray x) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [hu, pin_self]
    · intro j _ hj
      simp [pin, hi j hj]
    · simp
  have h₁ := abs_le.mp (hg u u.orthonormal)
  have h₂ := abs_le.mp (hp u u.orthonormal)
  rw [← hdif]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem phase_positive [FiniteDimensional 𝕜 E] [CompleteSpace E]
    [Nonempty (Fin (Module.finrank 𝕜 E))]
    {f g : E → ℝ} {c ε k : ℝ} (hc : c ≤ 1) (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hf : Frames 𝕜 (Fin (Module.finrank 𝕜 E)) f c ε)
    (hn : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hg : Frames 𝕜 (Fin (Module.finrank 𝕜 E)) g c ε)
    (hgn : ∀ x, ‖x‖ = 1 → 0 ≤ g x)
    (hgap : ∀ x, ‖x‖ = 1 → |f x - g x| ≤ 2 * ε)
    {A : E →L[𝕜] E} (ha : A.toLinearMap.IsSymmetric)
    (he : ∀ x, ‖x‖ = 1 → |g x - quad A x| ≤ k * ε) :
    ∃ B : E →L[𝕜] E, B.IsPositive ∧ TraceCeiling B 1 ∧
      ∀ x, ‖x‖ = 1 → |f x - quad B x| ≤ (2 * k + 3) * ε := by
  by_cases h : 0 ≤ c
  · obtain ⟨B, hB, ht, _, herr⟩ := normalized_positive hg hgn h ha he
    refine ⟨B, hB, fun n w hw => (ht n w hw).trans hc, fun x hx => ?_⟩
    have h₁ := abs_le.mp (herr x hx)
    have h₂ := abs_le.mp (hgap x hx)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨0, ?_, ?_, ?_⟩
    · exact ContinuousLinearMap.isPositive_zero
    · intro n w hw
      simp [quad]
    · intro x hx
      have hb := frame_point_le (Fintype.card_fin _).symm hf hn hx
      simp only [quad, ContinuousLinearMap.zero_apply, inner_zero_left, map_zero,
        sub_zero, abs_of_nonneg (hn x hx)]
      linarith [mul_nonneg hk hε]


/-- The phase sampler and kernel are the external analytic inputs. The
projection estimate is needed only on bounded measurable ray functions. -/
theorem sampled_projection {P Ω : Type*} [MeasurableSpace P] [MeasurableSingletonClass P]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : Measure P} [NoAtoms μ] {K : E → P → ℝ} {ray : E → P}
    {lift : P → Ω → E} {f : E → ℝ} {c ε v : ℝ} {A : E →L[𝕜] E}
    (hf : Frames 𝕜 ι f c ε)
    (hr : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ray y = ray x → ∃ z : 𝕜, x = z • y)
    (hs : ∀ y, ‖y‖ = 1 → ∀ ω, ‖lift (ray y) ω‖ = 1 ∧
      ∃ z : 𝕜, lift (ray y) ω = z • y)
    (hi : ∀ a, Integrable (fun ω => f (lift a ω)) ν)
    (hg : Measurable (average ν f lift)) (hb : ∃ M, ∀ a, |average ν f lift a| ≤ M)
    (hK : ∀ h : P → ℝ, Measurable h → (∃ M, ∀ a, |h a| ≤ M) →
      Frames 𝕜 ι (fun y => h (ray y)) c ε →
      ∀ x, ‖x‖ = 1 → |h (ray x) - ∫ a, K x a * h a ∂μ| ≤ v * ε)
    (hA : ∀ x, ‖x‖ = 1 → quad A x = ∫ a, K x a * average ν f lift a ∂μ) :
    ∀ x, ‖x‖ = 1 → |f x - quad A x| ≤ v * ε :=
  common_projection hg hb (fun _ hx => pinned_frames hf hr hs hi hx) hK hA

/-- Scalar shift on a signed diagonal; its cost is the mean trace deficit. -/
theorem shift_trace [Nonempty ι] (u : OrthonormalBasis ι 𝕜 E)
    (p : ι → ℝ) {b ε : ℝ} (ht : |(∑ i, p i) - b| ≤ ε) :
    ∃ B : E →L[𝕜] E, B.toLinearMap.IsSymmetric ∧ (∑ i, quad B (u i)) = b ∧
      ∀ x, ‖x‖ = 1 →
        |quad B x - quad (diagonal (𝕜 := 𝕜) u p) x| ≤ ε / Fintype.card ι := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by
    unfold d
    exact_mod_cast Fintype.card_pos (α := ι)
  let q := fun i => p i + (b - ∑ j, p j) / d
  refine ⟨diagonal u q, diagonal_symmetric u q, ?_, fun _ hx => diagonal_comparison u ?_ hx⟩
  · rw [diagonal_trace u.orthonormal]
    unfold q
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ i, p i) + d * ((b - ∑ i, p i) / d) = b
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  · intro i
    unfold q
    rw [add_sub_cancel_left, abs_div, abs_of_pos hd, abs_sub_comm b]
    exact div_le_div_of_nonneg_right ht hd.le

end ProjectiveMomentLifting.Positive
