import ProjectiveMomentLifting.DuoBound
import ProjectiveMomentLifting.CyclicProjective
import ProjectiveMomentLifting.SamplingMatrix

/-! Cancellation of the affine height term for two laws with equal moments. -/
noncomputable section
namespace ProjectiveMomentLifting.Duo
open MeasureTheory Haar JointBound
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset

lemma projected_height (v : Quotient.Vec ℝ 3) (y : Space) :
    height ℝ (Sampling.vector v) y =
      ⟪Cyclic.projector (fun j => y j), Cyclic.projector v⟫ := by
  rw [Cyclic.gram,height,Real.norm_eq_abs,sq_abs,PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  rfl

section
variable {ι : Type*} [Fintype ι] {a b : Cyclic.Law ι} {v : ι → Quotient.Vec ℝ 3}

lemma equal_height (h : Cyclic.EqualMoment a b v) (y : Space) :
    (∑ i, a.w i * height ℝ (Sampling.vector (v i)) y) =
      ∑ i, b.w i * height ℝ (Sampling.vector (v i)) y := by
  simp_rw [projected_height]
  have e := Cyclic.mean_eq h
  have l := congrArg (fun z => ⟪Cyclic.projector (fun j => y j),z⟫) e
  simpa only [← Cyclic.inner_mean,Function.comp_apply] using l

lemma affine_zero (h : Cyclic.EqualMoment a b v) (y : Space) (r : ℝ) :
    ∑ i, (a.w i-b.w i)/2 * (r * (3+(15/2*height ℝ (Sampling.vector (v i)) y-3/2))) = 0 := by
  have eq (i) : (a.w i-b.w i)/2 * (r * (3+(15/2*height ℝ (Sampling.vector (v i)) y-3/2))) =
      r*(3/4)*(a.w i-b.w i) + r*(15/4)*
        (a.w i*height ℝ (Sampling.vector (v i)) y - b.w i*height ℝ (Sampling.vector (v i)) y) := by ring
  simp_rw [eq,sum_add_distrib,← mul_sum,sum_sub_distrib,a.mass,b.mass,equal_height h]
  ring

lemma signed_bound (a b : Cyclic.Law ι) (g : ι → ℝ) (hg : ∀ i, |g i| ≤ 3) :
    |∑ i, (a.w i-b.w i)/2*g i| ≤ 3 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (a.w i + b.w i)/2 * 3 := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have l := abs_sub (a.w i) (b.w i)
      rw [abs_of_nonneg (a.pos i),abs_of_nonneg (b.pos i)] at l
      exact mul_le_mul (div_le_div_of_nonneg_right l (by norm_num)) (hg i)
        (abs_nonneg _) (by have := a.pos i; have := b.pos i; positivity)
    _ = 3 := by
      simp only [← sum_mul,div_eq_mul_inv,sum_add_distrib,a.mass,b.mass]
      norm_num

end

lemma int_product {f : Space → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (u : Space) {g : Space → ℝ} (hg : Continuous g) :
    Integrable (fun y => f y*g y) (sphere ℝ u) := by
  have hi : Integrable g (sphere ℝ u) :=
    (integrable_map_measure hg.aestronglyMeasurable (eval_cont u).measurable.aemeasurable).mpr
      (compactInt (hg.comp (eval_cont u)))
  exact hi.bdd_mul hf.aestronglyMeasurable ⟨C,fun y => hb y⟩

theorem cancel {f : Space → ℝ} (hf : Measurable f) (he : ∀ y, f (-y) = f y)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (hr : ∀ v : Fin 3 → Space, Orthonormal ℝ v → |∑ i, f (v i)| ≤ 1)
    (ι : Type*) [Fintype ι] (a b : Cyclic.Law ι) (v : ι → Quotient.Vec ℝ 3)
    (hv : ∀ i, Quotient.UnitVec (v i)) (h : Cyclic.EqualMoment a b v) :
    let x := fun i => Sampling.vector (v i)
    |∑ i, (a.w i-b.w i)/2 * (f (x i) -
      ∫ y, f y*Cyclic.density (Real.sqrt (height ℝ (x i) y)) ∂sphere ℝ (x i))| ≤ 3 := by
  intro x
  let u := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  have hx (i) : ‖x i‖ = 1 := Sampling.vector_unit (hv i)
  have mu (i) : sphere ℝ (x i) = sphere ℝ u := Haar.independent (hu.trans (hx i).symm)
  let d (i : ι) (y : Space) := Cyclic.density (Real.sqrt (height ℝ (x i) y))
  let r (i : ι) (y : Space) := 3 + (15/2*height ℝ (x i) y - 3/2)
  have cd (i) : Continuous (d i) :=
    ((Cyclic.continuous_ev Cyclic.radial).comp (Real.continuous_sqrt.comp
      (height_cont (𝕜 := ℝ) (x i)))).div_const _
  have cr (i) : Continuous (r i) := by
    unfold r
    exact continuous_const.add ((continuous_const.mul (height_cont _)).sub continuous_const)
  let q i := (a.w i-b.w i)/2
  let g i := f (x i) - ∫ y, f y*d i y ∂sphere ℝ u
  let t i := ∫ y, f y*r i y ∂sphere ℝ u
  have e (i) : |g i-t i| ≤ 3 := by
    have l := bound hf he hb hr (hx i)
    rw [mu i] at l
    unfold g t
    rw [sub_sub,← integral_add (int_product hf hb u (cd i)) (int_product hf hb u (cr i))]
    simp only [← mul_add,d,r,← add_assoc]
    exact l
  have zero : ∑ i, q i*t i = 0 := by
    unfold t
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum _ (fun i _ => (int_product hf hb u (cr i)).const_mul (q i))]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => affine_zero h y (f y))
  have l := signed_bound a b _ e
  simp_rw [mul_sub,sum_sub_distrib] at l
  change |(∑ i, q i*g i) - ∑ i, q i*t i| ≤ 3 at l
  rw [zero,sub_zero] at l
  simp_rw [mu]
  exact l
