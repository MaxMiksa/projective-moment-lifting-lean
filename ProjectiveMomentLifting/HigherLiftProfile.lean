import ProjectiveMomentLifting.OrbitLaw
import ProjectiveMomentLifting.HigherBeta
import ProjectiveMomentLifting.ListLaws

/-! The one-variable profile of a bounded observable averaged over isotropic axes. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

theorem abs_mean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : Ω → ℝ} (h : ∀ᵐ x ∂ν, |g x| ≤ B) :
    |∫ x, g x ∂ν| ≤ B := by
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := ν) (f := g) (C := B) h

variable (𝕜) in
def test (a w : E) (μ : Measure E) (f : E → ℝ) (t : ℝ) :=
  ∫ x, ∫ y, f y ∂latitude (𝕜 := 𝕜) a w x t ∂μ

theorem joint (a w : E) (hf : Measurable f) :
    Measurable (fun p : E × ℝ => ∫ y, f y ∂latitude (𝕜 := 𝕜) a w p.1 p.2) := by
  have he (p : E × ℝ) : (∫ y, f y ∂latitude (𝕜 := 𝕜) a w p.1 p.2) =
      ∫ u, f (sample a w p.1 p.2 u) ∂uniform (fixer 𝕜 a) :=
    integral_map (sample_fixed _ _ _ _).aemeasurable hf.aestronglyMeasurable
  simp_rw [he]
  exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f := fun p : E × ℝ => fun u : fixer 𝕜 a => f (sample a w p.1 p.2 u))
    (hf.comp (sample_measurable a w)).stronglyMeasurable)

theorem measurable_test (a w : E) (μ : Measure E) [IsProbabilityMeasure μ]
    (hf : Measurable f) : Measurable (test 𝕜 a w μ f) :=
  StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f := fun t x => ∫ y, f y ∂latitude (𝕜 := 𝕜) a w x t)
    ((joint (𝕜 := 𝕜) a w hf).comp measurable_swap).stronglyMeasurable)

theorem test_bound (a w : E) (hc : ∀ y, |f y| ≤ C) (t : ℝ) :
    |test 𝕜 a w μ f t| ≤ C :=
  abs_mean (Filter.Eventually.of_forall fun _ => abs_mean (Filter.Eventually.of_forall hc))

omit [IsProbabilityMeasure μ] in
theorem at_one (ha : ‖a‖ = 1) (w : E) (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) (hf : Measurable f) :
    test 𝕜 a w μ f 1 = ∫ x, f x ∂μ := by
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  have he (u : fixer 𝕜 a) : sample a w x 1 u = x := by
    simp only [sample,meridian,Real.sqrt_one,sub_self,Real.sqrt_zero,
      RCLike.ofReal_one,RCLike.ofReal_zero,zero_smul,one_smul,add_zero,
      show u.val.val a = a from u.property]
    exact rotation_self (ha.trans hx.symm) (𝕜 := 𝕜)
  rw [latitude,integral_map (sample_fixed _ _ _ _).aemeasurable hf.aestronglyMeasurable]
  simp [he]

variable {d : ℕ} (b : OrthonormalBasis (Fin d) 𝕜 E)

include b in
theorem haar_mean (ha : ‖a‖ = 1) (hf : Measurable f) (hc : ∀ y, |f y| ≤ C)
    (hr : ∀ u : OrthonormalBasis (Fin d) 𝕜 E, |∑ i, f (u i)| ≤ B) :
    |(d:ℝ)*(∫ y, f y ∂sphere 𝕜 a)| ≤ B := by
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun u : G => f (u.val (b i))) (uniform G) :=
    bounded_integral (hf.comp (eval_cont _).measurable) (fun _ => hc _)
  have he (i : Fin d) :
      (∫ u : G, f (u.val (b i)) ∂uniform G) = ∫ y, f y ∂sphere 𝕜 a := by
    rw [← independent (𝕜 := 𝕜) (ha.trans (b.norm_eq_one i).symm),sphere,
      integral_map (eval_cont _).measurable.aemeasurable hf.aestronglyMeasurable]
  have h : |∫ u : G, ∑ i, f (u.val (b i)) ∂uniform G| ≤ B :=
    abs_mean (Filter.Eventually.of_forall fun u => hr (b.map (unitary.linearIsometryEquiv u)))
  rw [integral_finset_sum _ hi] at h
  simpa [he] using h

set_option maxHeartbeats 450000 in
include b in
theorem simplex_test (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) (hf : Measurable f) (hp : Phase f 𝕜)
    (hc : ∀ y, |f y| ≤ C)
    (hr : ∀ u : OrthonormalBasis (Fin d) 𝕜 E, |∑ i, f (u i)| ≤ B)
    (q : ListLaws.Law d) :
    |∫ t, ∑ i, test 𝕜 a w μ f (t i) ∂q.μ| ≤ B := by
  apply abs_mean
  filter_upwards [q.support] with t ht
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun x => ∫ y, f y ∂latitude (𝕜 := 𝕜) a w x (t i)) μ :=
    by
      have hm := (joint (𝕜 := 𝕜) a w hf).comp
        (show Measurable (fun x : E => (x,t i)) from measurable_id.prodMk measurable_const)
      exact bounded_integral (ν := μ) (C := C) hm (fun x =>
        abs_mean (ν := latitude (𝕜 := 𝕜) a w x (t i)) (Filter.Eventually.of_forall hc))
  unfold test
  rw [← integral_finset_sum _ hi]
  apply abs_mean
  filter_upwards [hs] with x hx
  have hj (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun z => f (z i)) (frameLaw b a x t) :=
    bounded_integral (hf.comp (measurable_pi_apply i)) (fun _ => hc _)
  simp_rw [← column_integral b ha hw ho hx ht.1 ht.2 hf hp]
  rw [← integral_finset_sum _ hj]
  apply abs_mean
  filter_upwards [frame_support b ha hx ht.1 ht.2] with z hz
  haveI : Nonempty (Fin d) := by
    by_contra h
    haveI : IsEmpty (Fin d) := not_nonempty_iff.mp h
    simpa using ht.2
  have hz' := hz.1.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simpa using (Module.finrank_eq_card_basis b.toBasis).symm)
  simpa only [OrthonormalBasis.coe_mk] using hr (OrthonormalBasis.mk hz.1 hz'.ge)

end ProjectiveMomentLifting.HigherLift
