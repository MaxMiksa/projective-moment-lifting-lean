import ProjectiveMomentLifting.Transfer
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace ProjectiveMomentLifting.SequenceSpace
open MeasureTheory
open scoped InnerProductSpace
open Restriction Density Transfer

abbrev Space (𝕜 : Type*) [RCLike 𝕜] := Lp 𝕜 2 (Measure.count : Measure ℕ)
variable {𝕜 : Type*} [RCLike 𝕜]

def delta (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Space 𝕜 :=
  indicatorConstLp 2 (measurableSet_singleton n) (by simp) (1 : 𝕜)

lemma delta_apply (i j : ℕ) :
    delta 𝕜 j i = if i = j then 1 else 0 := by
  have h : (delta 𝕜 j : ℕ → 𝕜) =ᵐ[Measure.count]
      ({j} : Set ℕ).indicator (fun _ => (1 : 𝕜)) := indicatorConstLp_coeFn
  simpa [Set.indicator] using Measure.ae_count_iff.mp h i

lemma inner_delta (i : ℕ) (x : Space 𝕜) : ⟪delta 𝕜 i, x⟫_𝕜 = x i := by
  unfold delta
  rw [L2.inner_indicatorConstLp_one, integral_singleton]
  simp [Measure.real]

theorem delta_orthonormal (𝕜 : Type*) [RCLike 𝕜] : Orthonormal 𝕜 (delta 𝕜) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_delta, delta_apply]

theorem delta_complete (𝕜 : Type*) [RCLike 𝕜] :
    (Submodule.span 𝕜 (Set.range (delta 𝕜)))ᗮ = ⊥ := by
  apply (complete_iff _).mpr
  intro x hx
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  exact Filter.Eventually.of_forall fun i => (inner_delta i x).symm.trans (hx i)

theorem infinite_dimensional (𝕜 : Type*) [RCLike 𝕜] : ¬ FiniteDimensional 𝕜 (Space 𝕜) := by
  intro h
  haveI := (delta_orthonormal 𝕜).linearIndependent.finite
  exact not_finite ℕ

lemma coordinate_mass {f : Space 𝕜 → ℝ} {ε : ℝ} (hb : BasisMass 𝕜 f ε) :
    ∃ a : ℝ, HasSum (fun i => f (delta 𝕜 i)) a ∧ |a - 1| ≤ ε :=
  hb.apply (delta_orthonormal 𝕜) (delta_complete 𝕜)

theorem seven {f : Space ℝ → ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hb : BasisMass ℝ f ε) (laws : FiniteLaws ℝ 2 f) :
    ∃ T : Space ℝ →L[ℝ] Space ℝ, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ 7 * ε :=
  Transfer.seven (infinite_dimensional ℝ) he hf hb laws

theorem nine {f : Space ℂ → ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hb : BasisMass ℂ f ε) (laws : FiniteLaws ℂ 1 f) :
    ∃ T : Space ℂ →L[ℂ] Space ℂ, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ 9 * ε :=
  Transfer.nine (infinite_dimensional ℂ) he hf hb laws


open Positive Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {T : E →L[𝕜] E}

lemma compression_bound (hp : T.IsPositive) (V : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 V)
    {n : ℕ} {w : Fin n → E} (hw : Orthonormal 𝕜 w) :
    ∑ i, q T (V.orthogonalProjection (w i)) ≤ ∑ j, q T (b j) := by
  let A := V.orthogonalProjection.comp (T.comp V.subtypeL)
  have ha : A.IsPositive := hp.orthogonalProjection_comp V
  obtain ⟨u, hu⟩ := spectral_diagonal
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha.1)
  let v := fun i => (u i : E)
  have hv : Orthonormal 𝕜 v :=
    ⟨fun i => u.norm_eq_one i, fun _ _ h => u.orthonormal.2 h⟩
  let p := fun i => quad A (u i)
  have hq (x : V) : q T x = quad (diagonal (𝕜 := 𝕜) u p) x := by
    change q T x = quad (diagonal (𝕜 := 𝕜) u (fun i => quad A (u i))) x
    rw [← hu]
    exact congrArg RCLike.re (V.inner_orthogonalProjection_eq_of_mem_right x (T x)).symm
  have he (x : E) : q T (V.orthogonalProjection x) = quad (diagonal (𝕜 := 𝕜) v p) x := by
    rw [hq, quad_diagonal, quad_diagonal]
    simp only [Submodule.inner_orthogonalProjection_eq_of_mem_left, v]
  simp_rw [he]
  apply (finite_trace_le hv (p := p) (fun i => ha.2 _) hw Finset.univ).trans
  simp_rw [hq, quad_diagonal]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  simp_rw [norm_inner_symm (𝕜 := 𝕜) (u i), b.sum_sq_norm_inner, u.norm_eq_one, one_pow, mul_one]
  exact le_rfl

/-- One complete orthonormal family computes the full positive trace. -/
theorem trace_formula {ι : Type*} {b : ι → E} (hb : Orthonormal 𝕜 b)
    (hc : (Submodule.span 𝕜 (Set.range b))ᗮ = ⊥) {t : ℝ}
    (hp : T.IsPositive) (ht : HasTrace T t) : HasSum (fun i => q T (b i)) t := by
  classical
  have upper (s : Finset ι) : ∑ i ∈ s, q T (b i) ≤ t := by
    let e := (Fintype.equivFin s).symm
    have h := ht.1 _ _ (hb.comp (fun i => (e i).val) (Subtype.val_injective.comp e.injective))
    change ∑ i, q T (b (e i).val) ≤ t at h
    rw [← Finset.sum_attach s (fun i => q T (b i))]
    exact (e.sum_comp (fun j : s => q T (b j.val))).symm.le.trans h
  have hs : Summable (fun i => q T (b i)) :=
    summable_of_sum_le (fun i => hp.2 _) upper
  suffices (∑' i, q T (b i)) = t by rw [← this]; exact hs.hasSum
  refine le_antisymm (le_of_tendsto hs.hasSum (Eventually.of_forall upper)) (ht.2 _ ?_)
  intro n w hw
  let U := fun s : Finset ι => Submodule.span 𝕜 (s.image b : Set E)
  haveI (s : Finset ι) : FiniteDimensional 𝕜 (U s) :=
    FiniteDimensional.span_of_finite 𝕜 (Finset.finite_toSet _)
  have hm : Monotone U := fun _ _ h => Submodule.span_mono (Finset.coe_subset.mpr
    (Finset.image_mono b h))
  have hd : ⊤ ≤ (⨆ s, U s).topologicalClosure := by
    have h : Submodule.span 𝕜 (Set.range b) ≤ ⨆ s, U s := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (le_iSup U {i}) (Submodule.subset_span (by simp))
    exact (Submodule.topologicalClosure_eq_top_iff.mpr hc).ge.trans
      (Submodule.topologicalClosure_mono h)
  have hq : Continuous (q T) := RCLike.continuous_re.comp (T.continuous.inner continuous_id)
  apply le_of_tendsto_of_tendsto (tendsto_finset_sum Finset.univ fun i _ =>
    hq.continuousAt.tendsto.comp (Submodule.orthogonalProjection_tendsto_self U hm (w i) hd))
    hs.hasSum
  filter_upwards with s
  have h := compression_bound hp (U s) (OrthonormalBasis.span hb s) hw
  apply h.trans
  rw [← Finset.sum_attach s (fun i => q T (b i))]
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    congrArg (q T) (OrthonormalBasis.span_apply hb s i))

theorem coordinate_trace (T : Space 𝕜 →L[𝕜] Space 𝕜) (ht : NormalDensity T) :
    HasSum (fun i => q T (delta 𝕜 i)) 1 :=
  trace_formula (delta_orthonormal 𝕜) (delta_complete 𝕜) ht.1 ht.2

end ProjectiveMomentLifting.SequenceSpace
