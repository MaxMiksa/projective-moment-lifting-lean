import ProjectiveMomentLifting.SharpDensity
import ProjectiveMomentLifting.LocalFitHull
import ProjectiveMomentLifting.TraceFit

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open MeasureTheory SharpDensity Positive Density Rates Module Real
open scoped InnerProductSpace Classical
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [FiniteDimensional 𝕜 E] [CompleteSpace E] {ε : ℝ}

lemma signed_orbit (S : Submodule 𝕜 E) {f : E → ℝ} {c : ℝ}
    (hm : @Measurable E ℝ (borel E) _ f)
    (hn : ∀ x, ‖x‖ = 1 → |f x| ≤ 4)
    (hf : Frames 𝕜 (Fin (Module.finrank 𝕜 E)) f c ε)
    :
    ∃ F : S → ℝ, (∀ x, |F x| ≤ 4) ∧
      (∀ x : S, ‖x‖ = 1 → F x = f x) ∧
      ∀ (b : Fin (Module.finrank 𝕜 E) → E), Orthonormal 𝕜 b →
        |(∑ i, F (S.orthogonalProjection (b i))) - c| ≤ ε := by
  letI := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  letI := borel Sᗮ
  haveI : BorelSpace Sᗮ := ⟨rfl⟩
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
    refine (integrable_const (4 : ℝ)).mono' (hm.comp hm').aestronglyMeasurable ?_
    filter_upwards with u
    have h' := (hnorm z u).trans h
    exact hn _ h'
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
      simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun u => f (A z u)) (C := 4)
        (Filter.Eventually.of_forall fun u => hn _ ((hnorm z u).trans hz))
    simp [F, h]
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


variable (𝕜) in
def restricted (F : E → ℝ) (c : ℝ) (d : ℕ) :=
  ∀ (ι : Type) [Fintype ι] (w : ι → E), ParsevalList 𝕜 w → Fintype.card ι ≤ d →
    |(∑ i, F (w i)) - c| ≤ 1

lemma projected (S : Submodule 𝕜 E) {h : E → ℝ} {c : ℝ}
    (hm : @Measurable E ℝ (borel E) _ h)
    (hu : ∀ x, ‖x‖ = 1 → |h x| ≤ 4)
    (hf : Frames 𝕜 (Fin (finrank 𝕜 E)) h c 1) :
    ∃ (F : S → ℝ) (a b : ℝ), F 0 = 0 ∧ (∀ x y, |F x - F y| ≤ 8) ∧
      (∀ x : S, ‖x‖ = 1 → F x = h x - a) ∧ restricted 𝕜 F b (finrank 𝕜 E) := by
  obtain ⟨G,hG,he,hb⟩ := signed_orbit S hm hu hf
  refine ⟨fun x => G x - G 0,G 0,c - (finrank 𝕜 E : ℝ) * G 0,sub_self _,?_,?_,?_⟩
  · intro x y
    rw [sub_sub_sub_cancel_right]
    exact (abs_sub _ _).trans (by linarith [hG x,hG y])
  · intro x hx
    exact congrArg (· - G 0) (he x hx)
  · intro ι _ w hw hl
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    convert padded S G hb w hw hl using 2
    ring


end ProjectiveMomentLifting.LocalFit
