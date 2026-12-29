import ProjectiveMomentLifting.HigherLiftProfile
import ProjectiveMomentLifting.PlaneMoments

/-! Disintegration commutes with averaging the axes. The first two centered
moments vanish by probability and isotropy respectively. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open PlaneMoments
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

theorem dim : 3 ≤ p.d := by nlinarith [p.order,p.threshold]

theorem shape_lower : 1/2 ≤ 1/(p.n:ℝ) := by
  rcases p.field with h|h <;> rw [h] <;> norm_num

set_option maxHeartbeats 900000 in
include b in
theorem average_weight (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) (hf : Measurable f) (hp : Phase f 𝕜)
    (hc : ∀ y, |f y| ≤ C) {g : ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0:ℝ) 1, |g t| ≤ M) :
    (∫ t, g t * test 𝕜 a w μ f t ∂Beta.base p.d (1/(p.n:ℝ))) =
      ∫ y, (∫ x, g (height 𝕜 x y) ∂μ) * f y ∂sphere 𝕜 a := by
  let α : ℝ := 1/(p.n:ℝ)
  have hα : 0 < α := by unfold α; linarith [shape_lower p]
  have hd : 1 < (p.d:ℝ) := by exact_mod_cast (show 1 < p.d by have := dim p;omega)
  let ν := Beta.base p.d α
  haveI : IsProbabilityMeasure ν := Beta.probability hα (mul_pos (sub_pos.mpr hd) hα)
  have he : Module.finrank 𝕜 E = p.d := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hd' : 2 ≤ Module.finrank 𝕜 E := by have := dim p;omega
  let L := fun (x : E) (t : ℝ) => ∫ y, f y ∂latitude (𝕜 := 𝕜) a w x t
  have hi : Integrable (Function.uncurry (fun t x => g t * L x t)) (ν.prod μ) := by
    have hm := (hg.comp (measurable_fst (β := E))).mul ((joint (𝕜 := 𝕜) a w hf).comp measurable_swap)
    apply (integrable_const (M*C)).mono' hm.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ t ∂ν, t ∈ Set.Ioo (0:ℝ) 1 from Beta.support _ _)] with z hz
    simp only [Function.uncurry,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hM _ (Set.Ioo_subset_Icc_self hz))
      (abs_mean (Filter.Eventually.of_forall hc)) (abs_nonneg _) ((abs_nonneg _).trans (hM 0 (by simp)))
  have hj : Integrable (Function.uncurry (fun x y => g (height 𝕜 x y)*f y))
      (μ.prod (sphere 𝕜 a)) := by
    letI := FiniteDimensional.proper 𝕜 E
    have hm : Continuous (fun z : E × E => height 𝕜 z.1 z.2) :=
      (continuous_fst.inner continuous_snd).norm.pow 2
    apply (integrable_const (M*C)).mono'
      (((hg.comp hm.measurable).mul (hf.comp measurable_snd)).aestronglyMeasurable)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,Measure.quasiMeasurePreserving_snd.ae (Haar.support (𝕜 := 𝕜) ha)] with z hx hy
    simp only [Function.uncurry,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hM _ (height_mem hx hy)) (hc _) (abs_nonneg _)
      ((abs_nonneg _).trans (hM 0 (by simp)))
  calc
    _ = ∫ t, ∫ x, g t * L x t ∂μ ∂ν := by simp_rw [integral_const_mul]; rfl
    _ = ∫ x, ∫ t, g t * L x t ∂ν ∂μ := integral_integral_swap hi
    _ = ∫ x, ∫ y, g (height 𝕜 x y)*f y ∂sphere 𝕜 a ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      have e := latitude_disintegration hd' hn ha hw ho hx hf hp hc hg hM
      rw [he] at e
      exact e
    _ = _ := by rw [integral_integral_swap hj]; simp_rw [integral_mul_const]


include b in
theorem initial (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hi : ∀ y : E, ‖y‖ = 1 → (p.d:ℝ)*(∫ x, height 𝕜 x y ∂μ) = 1)
    (hf : Measurable f) (hp : Phase f 𝕜) (hc : ∀ y, |f y| ≤ C) :
    let g := shift p (1/(p.n:ℝ)) (test 𝕜 a w μ f) (∫ y, f y ∂sphere 𝕜 a)
    g 0 0 = 0 ∧ g 1 0 = 0 := by
  have hα : 0 < 1/(p.n:ℝ) := by linarith [shape_lower p]
  have hd : 1 < (p.d:ℝ) := by exact_mod_cast (show 1 < p.d by have := dim p;omega)
  simp only [shift,Nat.cast_zero,add_zero,Nat.cast_one,sub_eq_zero]
  constructor
  · have h := average_weight p b hn ha hw ho hs hf hp hc (g := fun _ => 1) measurable_const (M := 1) (by simp)
    simpa [Beta.base] using h
  · have h := average_weight p b hn ha hw ho hs hf hp hc (g := id) measurable_id (M := 1) (fun t ht => by
      rw [id_eq,abs_of_nonneg ht.1];exact ht.2)
    simp only [id_eq,Beta.base] at h
    rw [Beta.tilt_left hα (mul_pos (sub_pos.mpr hd) hα), h,
      show (1/(p.n:ℝ)+((p.d:ℝ)-1)*(1/(p.n:ℝ)))/(1/(p.n:ℝ)) = p.d by
        rw [div_eq_iff hα.ne'];ring,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Haar.support (𝕜 := 𝕜) ha] with y hy
    rw [← mul_assoc,hi y hy,one_mul]

end ProjectiveMomentLifting.HigherLift
