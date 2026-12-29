import ProjectiveMomentLifting.CyclicTransfer

noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 1800000

/-- Perpendicular circle averages of the zonal profile. -/
def Eigen (p : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ {x z y : Space}, ‖x‖ = 1 → ‖z‖ = 1 → ‖y‖ = 1 → ⟪x,y⟫ = 0 →
    Haar.average ℝ x (fun u => p (height ℝ z u)) y = p (height ℝ z x) * c

set_option synthInstance.maxHeartbeats 160000

/-- Right translation by the stabilizer fixes the first column while
averaging the other. The axis is pulled back by the outer rotation. -/
theorem profile_pair (a b x : Space) {p : ℝ → ℝ} (hp : Continuous p) {g : Space → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ U : Rot, |g (U.val a)| ≤ B) :
    pair a b g (fun y => p (height ℝ x y)) =
      ∫ U : Rot, g (U.val a) *
        Haar.average ℝ a (fun y => p (height ℝ ((U⁻¹).val x) y)) b ∂uniform Rot := by
  have cp : Continuous (fun y => p (height ℝ x y)) := hp.comp (height_cont x)
  let k (U : Rot) := g (U.val a) * p (height ℝ x (U.val b))
  have ck : Measurable k := (hg.comp (eval_cont a).measurable).mul
    (cp.comp (eval_cont (𝕜 := ℝ) b)).measurable
  have ci : Measurable (fun q : Rot × fixer ℝ a => k (q.1 * q.2.val)) :=
    ck.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).measurable
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image
    ((cp.comp (eval_cont (𝕜 := ℝ) b)).abs.continuousOn)
  have bound (U : Rot) : ‖k U‖ ≤ B*C := by
    unfold k
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB U) (hC (mem_image_of_mem _ (mem_univ U))) (abs_nonneg _)
      ((abs_nonneg _).trans (hB U))
  have hi : Integrable (Function.uncurry (fun U (V : fixer ℝ a) => k (U * V.val)))
      ((uniform Rot).prod (uniform (fixer ℝ a))) :=
    (integrable_const (B*C)).mono' ci.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => bound _)
  have e := integral_integral_swap (μ := uniform Rot) (ν := uniform (fixer ℝ a))
    (f := fun U V => k (U * V.val)) hi
  letI : (uniform Rot).IsMulRightInvariant := Haar.right _
  have shift (V : fixer ℝ a) :
      (∫ U : Rot, k (U * V.val) ∂uniform Rot) = ∫ U : Rot, k U ∂uniform Rot :=
    integral_mul_right_eq_self (μ := uniform Rot) k V.val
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
  change g (U.val (V.val.val a)) * p (height ℝ x (U.val (V.val.val b))) = _
  rw [V.property]
  congr 2
  unfold height
  rw [← unitary.inner_map_map U⁻¹, inv]

theorem perpendicular_pair {p : ℝ → ℝ} {c : ℝ} (hp : Continuous p) (he : Eigen p c)
    {a b x : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a,b⟫ = 0) (hx : ‖x‖ = 1)
    {f : Space → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ U : Rot, |f (U.val a)| ≤ C) :
    pair a b f (fun y => p (height ℝ x y)) =
      c * ∫ y, f y * p (height ℝ x y) ∂sphere ℝ x := by
  have cp : Continuous (fun y => p (height ℝ x y)) := hp.comp (height_cont x)
  rw [profile_pair a b x hp hf hc, independent (𝕜 := ℝ) (ha.trans hx.symm), sphere,
    integral_map (eval_cont a).measurable.aemeasurable
      (hf.mul cp.measurable).aestronglyMeasurable, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  have hy : ‖(U⁻¹).val x‖ = 1 := (unitary.norm_map _ _).trans hx
  have e : (U⁻¹).val (U.val a) = a := by
    change (U⁻¹ * U).val a = a
    rw [inv_mul_cancel]; rfl
  have ht : height ℝ x (U.val a) = height ℝ ((U⁻¹).val x) a := by
    unfold height
    rw [← unitary.inner_map_map U⁻¹,e]
  rw [he ha hy hb ho,ht]
  ring

theorem single_count {p : ℝ → ℝ} {c : ℝ} (hp : Continuous p) (he : Eigen p c)
    {A : Columns} (ho : Orthonormal ℝ A) {x : Space} (hx : ‖x‖ = 1)
    {f : Space → ℝ} (hf : Measurable f) {C : ℝ}
    (hc : ∀ j (U : Rot), |f (U.val (A j))| ≤ C) :
    (∫ U : Rot, columnSum A f U * p (height ℝ x (U.val (A 2))) ∂uniform Rot) =
      (1+2*c)*(∫ y, f y*p (height ℝ x y) ∂sphere ℝ x) := by
  let g (y : Space) := p (height ℝ x y)
  have hg : Continuous g := hp.comp (height_cont x)
  have hi (i : Fin 3) : Integrable
      (fun U : Rot => f (U.val (A i)) * g (U.val (A 2))) (uniform Rot) := by
    have h := compactInt (μ := uniform Rot) (hg.comp (eval_cont (𝕜 := ℝ) (A 2)))
    apply (h.norm.const_mul C).mono'
    · exact ((hf.comp (eval_cont (𝕜 := ℝ) (A i)).measurable).mul
        (hg.comp (eval_cont (𝕜 := ℝ) (A 2))).measurable).aestronglyMeasurable
    · filter_upwards with U
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc i U) (norm_nonneg _)
  have diag : pair (A 2) (A 2) f g = ∫ y, f y * g y ∂sphere ℝ x := by
    rw [independent (𝕜 := ℝ) ((ho.1 2).trans hx.symm), sphere,
      integral_map (eval_cont (A 2)).measurable.aemeasurable
        (hf.mul hg.measurable).aestronglyMeasurable]
    rfl
  simp only [columnSum,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  change (∑ i, pair (A i) (A 2) f g) = (1+2*c) * ∫ y, f y * g y ∂sphere ℝ x
  rw [Fin.sum_univ_three,diag]
  unfold g
  rw [perpendicular_pair hp he (ho.1 0) (ho.1 2) (ho.2 (by decide)) hx hf (hc 0),
      perpendicular_pair hp he (ho.1 1) (ho.1 2) (ho.2 (by decide)) hx hf (hc 1)]
  ring

theorem radial_pair {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {a x : Space} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    (∫ U : Rot, p (height ℝ x (U.val a))*q (height ℝ x (U.val a)) ∂uniform Rot) =
      ∫ r in (0:ℝ)..1, p (r^2)*q (r^2) := by
  let g (r : ℝ) := p r * q r
  have hg : Continuous g := hp.mul hq
  have hh : Continuous (fun y => g (height ℝ x y)) := hg.comp (height_cont x)
  have e : (∫ y, g (height ℝ x y) ∂sphere ℝ a) = ∫ r in (0:ℝ)..1, g (r^2) := by
    obtain ⟨b,hb⟩ := Positive.basis_through (𝕜 := ℝ) (by simp [Space]) (0 : Fin 3) hx
    have m := Dirichlet.sphere_marginal b ha (by simp) 0
    rw [hb,Dirichlet.real_shape,Beta.base,Fintype.card_fin] at m
    norm_num at m
    rw [← integral_map (height_cont x).measurable.aemeasurable hg.aestronglyMeasurable,m,halfLaw]
  rw [sphere, integral_map (eval_cont a).measurable.aemeasurable hh.aestronglyMeasurable] at e
  exact e

end ProjectiveMomentLifting.Cyclic
