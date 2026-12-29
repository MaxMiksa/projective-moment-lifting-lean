import ProjectiveMomentLifting.CyclicFunk

noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 1800000
variable {x w z : Space}

set_option synthInstance.maxHeartbeats 160000
variable {a b : Space}

theorem average_pair (a b x : Space) (p : List ℤ) {g : Space → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ U : Rot, |g (U.val a)| ≤ B) :
    pair a b g (axial x p) =
      ∫ U : Rot, g (U.val a) * Haar.average ℝ a (axial b p) ((U⁻¹).val x) ∂uniform Rot := by
  let k (U : Rot) := g (U.val a) * axial x p (U.val b)
  have ck : Measurable k := (hg.comp (eval_cont a).measurable).mul
    ((axial_cont x p).comp (eval_cont (𝕜 := ℝ) b)).measurable
  have ci : Measurable (fun q : Rot × fixer ℝ a => k (q.1 * q.2.val⁻¹)) :=
    ck.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd).inv).measurable
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image
    (((axial_cont x p).comp (eval_cont (𝕜 := ℝ) b)).abs.continuousOn)
  have bound (U : Rot) : ‖k U‖ ≤ B*C := by
    unfold k
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB U) (hC (mem_image_of_mem _ (mem_univ U))) (abs_nonneg _)
      ((abs_nonneg _).trans (hB U))
  have hi : Integrable (Function.uncurry (fun U (V : fixer ℝ a) => k (U * V.val⁻¹)))
      ((uniform Rot).prod (uniform (fixer ℝ a))) :=
    (integrable_const (B*C)).mono' ci.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => bound _)
  have e := integral_integral_swap (μ := uniform Rot) (ν := uniform (fixer ℝ a))
    (f := fun U V => k (U * V.val⁻¹)) hi
  letI : (uniform Rot).IsMulRightInvariant := Haar.right _
  have shift (V : fixer ℝ a) :
      (∫ U : Rot, k (U * V.val⁻¹) ∂uniform Rot) = ∫ U : Rot, k U ∂uniform Rot :=
    integral_mul_right_eq_self (μ := uniform Rot) k V.val⁻¹
  simp only [shift] at e
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at e
  refine e.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with U
  rw [Haar.average, ← integral_const_mul]
  have inv (y : Space) : (U⁻¹).val (U.val y) = y := by
    change (U⁻¹ * U).val y = y
    rw [inv_mul_cancel]; rfl
  apply integral_congr_ae
  filter_upwards with V
  have hv : (V.val⁻¹).val a = a := (V⁻¹).property
  change g (U.val ((V.val⁻¹).val a)) * axial x p (U.val ((V.val⁻¹).val b)) = _
  rw [hv]
  congr 1
  unfold axial
  rw [heightSym]
  unfold height
  rw [← unitary.inner_map_map U⁻¹,inv,← unitary.inner_map_map V.val]
  have eb : V.val.val ((V.val⁻¹).val b) = b := by
    change (V.val * V.val⁻¹).val b = b
    rw [mul_inv_cancel]; rfl
  rw [eb]

theorem latitude_action (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ = 1)
    (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 32) {g : Space → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ U : Rot, |g (U.val a)| ≤ B) :
    pair a b g (axial x (leg k)) = zonal k (height ℝ b a) *
      ∫ y, g y * axial x (leg k) y ∂sphere ℝ a := by
  rw [average_pair _ _ _ _ hg hB, sphere,
    integral_map (eval_cont a).measurable.aemeasurable
      (hg.mul (axial_cont x _).measurable).aestronglyMeasurable, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  have hy : ‖(U⁻¹).val x‖ = 1 := (unitary.norm_map _ _).trans hx
  have e : (U⁻¹).val (U.val a) = a := by
    change (U⁻¹ * U).val a = a
    rw [inv_mul_cancel]; rfl
  have he : height ℝ x (U.val a) = height ℝ a ((U⁻¹).val x) := by
    rw [heightSym]
    unfold height
    rw [← unitary.inner_map_map U⁻¹,e]
  rw [average_leg ha hb hy k hk hu]
  simp only [axial, he]
  ring

end ProjectiveMomentLifting.Cyclic
