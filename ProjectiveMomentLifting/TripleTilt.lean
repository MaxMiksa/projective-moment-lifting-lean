import ProjectiveMomentLifting.WeightedCounting
import ProjectiveMomentLifting.RealIntegral

namespace ProjectiveMomentLifting.Triple
open MeasureTheory Real Weighted
local instance : IsProbabilityMeasure (Dirichlet.law flat) := Dirichlet.probability flatPos
local instance : IsProbabilityMeasure (Dirichlet.law tilted) := Dirichlet.probability tiltedPos

set_option maxHeartbeats 1100000

theorem domination {f : Weighted.Triple → ℝ} (hm : Measurable f)
    (hb : ∃ B, ∀ p, ‖f p‖ ≤ B) (hs : ∀ i p, f (Weighted.flip i p) = f p)
    (hn : ∀ p, (∀ i, 0 < p i) → ∑ i, p i = 1 → 0 ≤ f p) :
    (∫ p, f p ∂Dirichlet.law tilted) ≤ 11/7 * ∫ p, f p ∂Dirichlet.law flat := by
  have hi {g : Weighted.Triple → ℝ} (hg : Continuous g) :
      Integrable (fun p => g p * f p) (Dirichlet.law flat) := by
    simpa only [mul_comm] using (cubeInt flatPos hg).bdd_mul hm.aestronglyMeasurable hb
  have hj (μ : Measure Weighted.Triple) [IsProbabilityMeasure μ] : Integrable f μ := by
    obtain ⟨B,hB⟩ := hb
    exact (integrable_const B).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  rw [← symmetricTilt hm (hi (by unfold edge; fun_prop)) (hj _) hs,← integral_const_mul]
  apply integral_mono_ae (hi (by unfold S; fun_prop)) ((hj _).const_mul _)
  filter_upwards [Dirichlet.support flatPos] with p hp
  apply mul_le_mul_of_nonneg_right _ (hn p hp.1 hp.2)
  have le : S p ≤ 1 := by
    have h := hp.2
    rw [Fin.sum_univ_three] at h
    unfold S
    linarith [sq_nonneg (√(p 0)-√(p 1)),sq_nonneg (√(p 1)-√(p 2)),
      sq_nonneg (√(p 0)-√(p 2)),sq_sqrt (hp.1 0).le,sq_sqrt (hp.1 1).le,sq_sqrt (hp.1 2).le]
  nlinarith [pi_pos,RealIntegral.piBracket.2]

theorem tailLower {h : ℝ → ℝ} {C B : ℝ} (hm : Measurable h) (hb : ∀ t, |h t| ≤ C)
    (hr : ∀ p : Weighted.Triple, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∑ i, h (p i)) ≤ B) :
    B - 11/7*(B-3*(∫ t, h t ∂Beta.base 3 (1/2))) ≤
      ∫ q, ∑ i, h (q i) ∂LowLists.tail.μ := by
  let g := fun p : Weighted.Triple => ∑ i, h (p i)
  have mg : Measurable g := Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)
  have bg (p) : ‖g p‖ ≤ ∑ _i : Fin 3, C := (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => (Real.norm_eq_abs _).trans_le (hb _))
  have ig (μ : Measure Weighted.Triple) [IsProbabilityMeasure μ] : Integrable g μ :=
    (integrable_const _).mono' mg.aestronglyMeasurable (Filter.Eventually.of_forall bg)
  have flatEq : (∫ p, g p ∂Dirichlet.law flat) = 3*(∫ t, h t ∂Beta.base 3 (1/2)) := by
    have hi (i : Fin 3) : Integrable (fun p : Weighted.Triple => h (p i)) (Dirichlet.law flat) :=
      (integrable_const C).mono' (hm.comp (measurable_pi_apply i)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => hb _)
    unfold g
    rw [integral_finset_sum _ (fun i _ => hi i)]
    simp_rw [firstMarginal flat flatPos _ hm]
    norm_num [flat,Dirichlet.total,Beta.base]
  have sym (i p) : B-g (Weighted.flip i p) = B-g p :=
    congrArg (B - ·) (Equiv.sum_comp (Equiv.swap 0 i) (fun j => h (p j)))
  have le := domination (f := fun p => B-g p) (measurable_const.sub mg)
    ⟨‖B‖ + ∑ _i : Fin 3, C,fun p => (norm_sub_le _ _).trans (add_le_add le_rfl (bg p))⟩
    sym (fun p hp h => sub_nonneg.mpr (hr p (fun i => (hp i).le) h))
  rw [integral_sub (integrable_const _) (ig _),integral_sub (integrable_const _) (ig _),
    flatEq] at le
  rw [← tiltedCount hm hb]
  simp [Measure.real] at le
  change _ ≤ ∫ p, g p ∂Dirichlet.law tilted
  linarith

end ProjectiveMomentLifting.Triple
