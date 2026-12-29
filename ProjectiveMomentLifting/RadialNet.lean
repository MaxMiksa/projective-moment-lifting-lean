import ProjectiveMomentLifting.Discretization
import ProjectiveMomentLifting.MovingPrice
noncomputable section
namespace ProjectiveMomentLifting.Radial
open MeasureTheory
variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

lemma int_cont {f : A → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma finite_tests {ι : Type*} [Fintype ι] (g : ι → A → ℝ) (hg : ∀ i, Continuous (g i)) :
    ∃ (k : ℕ) (x : Fin k → A) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j, (∑ i, w i*g j (x i)) = ∫ u, g j u ∂μ := by
  let f : A → ι → ℝ := fun a i => g i a
  have hf : Continuous f := continuous_pi hg
  obtain ⟨k,w,x,_,hw,hs,h⟩ := Discretization.atomic μ hf
  refine ⟨k,x,w,hw,hs,fun j => ?_⟩
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have e := congrArg L h
  rw [map_sum,← L.integral_comp_comm (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at e
  exact e

lemma net {ι : Type*} [Fintype ι] (g : ι → A → ℝ) (hg : ∀ i, Continuous (g i))
    {S : Set C(A,ℝ)} (hS : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∃ (k : ℕ) (x : Fin k → A) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ j, (∑ i, w i*g j (x i)) = ∫ u, g j u ∂μ) ∧
      ∀ f ∈ S, |(∑ i, w i*f (x i)) - ∫ u, f u ∂μ| ≤ ε := by
  classical
  obtain ⟨T,_,ht,hc⟩ := hS.finite_cover_balls (half_pos he)
  letI := ht.fintype
  let v : ι ⊕ T → A → ℝ := Sum.elim g (fun j => j.val)
  have hv (j) : Continuous (v j) := by
    cases j with
    | inl i => exact hg _
    | inr i => exact i.val.continuous
  obtain ⟨k,x,w,hw,hs,h⟩ := finite_tests μ v hv
  refine ⟨k,x,w,hw,hs,fun j => h (.inl j),fun f hf => ?_⟩
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hc hf)
  obtain ⟨htq,hb⟩ := Set.mem_iUnion.mp hq
  have e : (∑ i, w i*q (x i)) = ∫ u, q u ∂μ := h (.inr ⟨q,htq⟩)
  have d (a : A) : |f a-q a| ≤ ε/2 := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist a).trans (Metric.mem_ball.mp hb).le
  have ds : |(∑ i, w i*f (x i)) - ∑ i, w i*q (x i)| ≤ ε/2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, w i*(ε/2) := Finset.sum_le_sum fun i _ => by
        rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (d _) (hw i)
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
  have di := norm_integral_le_of_norm_le_const (μ := μ) (f := fun a => f a-q a)
    (Filter.Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le (d a))
  rw [integral_sub (int_cont μ f.continuous) (int_cont μ q.continuous),Real.norm_eq_abs,
    show μ.real Set.univ = 1 by simp [Measure.real],mul_one] at di
  rw [e] at ds
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ds,abs_le.mp di]
