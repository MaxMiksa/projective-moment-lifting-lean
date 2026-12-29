import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Unique
import ProjectiveMomentLifting.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.LIntegral

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ProjectiveMomentLifting.GammaRatio

/-- Unit-rate gamma density, used only on the positive half-line. -/
def density (a x : ℝ) := Real.exp (-x) * x ^ (a - 1) / Real.Gamma a

def law (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (density a x))

variable {a b : ℝ}

theorem measurable_density (a : ℝ) : Measurable (density a) := by
  unfold density
  fun_prop

theorem density_pos (ha : 0 < a) {x : ℝ} (hx : 0 < x) : 0 < density a x :=
  div_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)) (Real.Gamma_pos_of_pos ha)

theorem probability (ha : 0 < a) : IsProbabilityMeasure (law a) := by
  have h : (∫ _ : ℝ, (1 : ℝ) ∂law a) = 1 := by
    rw [law, integral_withDensity_eq_integral_toReal_smul
      (measurable_density a).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ x in Ioi (0 : ℝ), density a x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [ENNReal.toReal_ofReal (density_pos ha hx).le, smul_eq_mul, mul_one]
      _ = 1 := by
        unfold density
        rw [integral_div, ← Real.Gamma_eq_integral ha, div_self (Real.Gamma_pos_of_pos ha).ne']
  rw [integral_const, smul_eq_mul, mul_one, Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

theorem support (a : ℝ) : ∀ᵐ x ∂law a, 0 < x :=
  Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioi)

private theorem scale {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in Ioo 0 s, f x) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal s * f (s * t) := by
  have h := Real.smul_map_volume_mul_left hs.ne'
  rw [abs_of_pos hs] at h
  have e : (fun x => s * x) ⁻¹' Ioo 0 s = Ioo 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h₁,h₂⟩
      constructor <;> nlinarith
    · rintro ⟨h₁,h₂⟩
      constructor <;> nlinarith
  have k := congrArg (fun μ : Measure ℝ => μ.restrict (Ioo 0 s)) h
  dsimp only at k
  have hm : Measurable (fun x => s * x) := measurable_const.mul measurable_id
  rw [Measure.restrict_smul, Measure.restrict_map hm measurableSet_Ioo, e] at k
  rw [← k, lintegral_smul_measure, lintegral_map hf hm, smul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem triangle (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), f x (x + y)) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal s * f (s * t) s := by
  let g := fun x s : ℝ => (Ioi x).indicator (f x) s
  have hg : Measurable (Function.uncurry g) := by
    exact hf.indicator (measurableSet_lt measurable_fst measurable_snd)
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), g x s := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hm : Measurable (fun y => x + y) := measurable_const.add measurable_id
      have e : (fun y => x + y) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext; simp
      have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
      unfold g
      rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_left
        (Ioi_subset_Ioi hx.le), ← lintegral_map hfx hm]
      conv_rhs => rw [← map_add_left_eq_self volume x, Measure.restrict_map hm measurableSet_Ioi, e]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), g x s :=
      lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have e : (fun x => g x s) = (Iio s).indicator (fun x => f x s) := by
        funext x
        by_cases h : x < s <;> simp [g, h]
      rw [e, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio]
      exact scale hs _ (hf.comp (measurable_id.prodMk measurable_const))

private theorem integrate_prod (μ ν : Measure ℝ) [SFinite ν]
    {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    [SFinite (ν.withDensity fun y => ENNReal.ofReal (q y))]
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(μ.withDensity fun x => ENNReal.ofReal (p x)).prod
      (ν.withDensity fun y => ENNReal.ofReal (q y))) =
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (p x) * (ENNReal.ofReal (q y) * f (x,y)) ∂ν ∂μ := by
  rw [lintegral_prod _ hf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hp.ennreal_ofReal hf.lintegral_prod_right']
  apply lintegral_congr_ae
  filter_upwards with x
  have hx : Measurable (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  simp only [Pi.mul_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _ hq.ennreal_ofReal hx,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

def split (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, z.1 / (z.1 + z.2))

theorem measurable_split : Measurable split := by unfold split; fun_prop

private def factor (a b : ℝ) :=
  Real.Gamma (a+b) * Beta.Z a b / (Real.Gamma a * Real.Gamma b)

private theorem jacobian (ha : 0 < a) (hb : 0 < b) {s t : ℝ}
    (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    s * (density a (s*t) * density b (s-s*t)) =
    factor a b * (density (a+b) s * (Beta.weight a b t / Beta.Z a b)) := by
  have h := Real.Gamma_pos_of_pos ha
  have k := Real.Gamma_pos_of_pos hb
  have u := Real.Gamma_pos_of_pos (add_pos ha hb)
  have v := Beta.Z_pos ha hb
  have ep : Real.exp (-s) = Real.exp (-(s*t)) * Real.exp (-(s-s*t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have pow : s ^ (a+b-1) = s ^ (a-1) * s ^ (b-1) * s := by
    rw [← Real.rpow_add hs, ← Real.rpow_add_one hs.ne']
    congr 1
    ring
  unfold density factor Beta.weight
  rw [ep, pow, show s-s*t = s*(1-t) by ring, Real.mul_rpow hs.le ht.1.le,
    Real.mul_rpow hs.le (sub_pos.mpr ht.2).le]
  field_simp
  ring

private theorem scaled_joint (ha : 0 < a) (hb : 0 < b) :
    ((law a).prod (law b)).map split =
      ENNReal.ofReal (factor a b) • (law (a+b)).prod (Beta.law a b) := by
  haveI := probability hb
  haveI := Beta.probability ha hb
  have hp : 0 < factor a b :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (add_pos ha hb)) (Beta.Z_pos ha hb))
      (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
  have hq : Measurable (fun t => Beta.weight a b t / Beta.Z a b) := by
    unfold Beta.weight
    fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_split, lintegral_smul_measure, smul_eq_mul]
  let g := fun x s : ℝ => ENNReal.ofReal (density a x) *
    (ENNReal.ofReal (density b (s-x)) * f (s,x/s))
  have hg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g
    have h₁ := measurable_density a
    have h₂ := measurable_density b
    fun_prop
  have h₁ := integrate_prod (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ)))
    (measurable_density a) (measurable_density b) (hf.comp measurable_split)
  have h₂ := integrate_prod (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioo (0 : ℝ) 1))
    (measurable_density (a+b)) hq hf
  change (∫⁻ z, (f ∘ split) z ∂(law a).prod (law b)) = _
  refine h₁.trans ?_
  refine Eq.trans ?_ (congrArg (fun v => ENNReal.ofReal (factor a b) * v) h₂.symm)
  refine Eq.trans ?_ ((triangle g hg).trans ?_)
  · simp only [g, add_sub_cancel_left, Function.comp_apply, split]
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hx := density_pos ha (mul_pos hs ht.1)
  have hy := density_pos hb (show 0 < s - s*t by nlinarith [ht.2])
  simp only [g, mul_div_cancel_left₀ _ hs.ne', ← mul_assoc]
  rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (mul_pos hs hx).le,
    ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul
      (mul_pos hp (density_pos (add_pos ha hb) hs)).le,
    mul_assoc s, jacobian ha hb hs ht, mul_assoc (factor a b)]

/-- Total and fraction are independent, with the indicated gamma and beta laws. -/
theorem joint (ha : 0 < a) (hb : 0 < b) :
    ((law a).prod (law b)).map split = (law (a+b)).prod (Beta.law a b) := by
  haveI := probability ha
  haveI := probability hb
  haveI := probability (add_pos ha hb)
  haveI := Beta.probability ha hb
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) (scaled_joint ha hb)
  simp [Measure.map_apply measurable_split] at h
  rw [scaled_joint ha hb, ← h, one_smul]

theorem sum (ha : 0 < a) (hb : 0 < b) :
    ((law a).prod (law b)).map (fun z => z.1 + z.2) = law (a+b) := by
  haveI := Beta.probability ha hb
  change Measure.map (Prod.fst ∘ split) _ = _
  rw [← Measure.map_map measurable_fst measurable_split, joint ha hb,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem ratio (ha : 0 < a) (hb : 0 < b) :
    ((law a).prod (law b)).map (fun z => z.1 / (z.1 + z.2)) = Beta.law a b := by
  haveI := probability (add_pos ha hb)
  haveI := Beta.probability ha hb
  change Measure.map (Prod.snd ∘ split) _ = _
  rw [← Measure.map_map measurable_snd measurable_split, joint ha hb,
    Measure.map_snd_prod, measure_univ, one_smul]


section Gaussian

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Half the real dimension; this is the shape parameter of the squared radius. -/
def shape (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Module.finrank ℝ E : ℝ) / 2

omit [MeasurableSpace E] [BorelSpace E] in
theorem shape_pos : 0 < shape E := by
  unfold shape
  exact div_pos (Nat.cast_pos.mpr Module.finrank_pos) zero_lt_two

private def radialWeight (t : ℝ) :=
  ENNReal.ofReal ((μ.real (ball 0 1) * shape E) * t ^ (shape E - 1))

private theorem radial_cdf (b : ℝ) :
    (μ.map (fun x => ‖x‖ ^ 2)) (Iic b) =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (radialWeight μ)) (Iic b) := by
  have hm : Measurable (fun x : E => ‖x‖ ^ 2) := by fun_prop
  rw [Measure.map_apply hm measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  by_cases hb : 0 ≤ b
  · have he : (fun x : E => ‖x‖ ^ 2) ⁻¹' Iic b = closedBall 0 (Real.sqrt b) := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_closedBall, dist_zero_right,
        Real.le_sqrt (norm_nonneg _) hb]
    have ha := shape_pos (E := E)
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (shape E - 1)) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h := hi.1.const_mul (μ.real (ball 0 1) * shape E)
    have hn : 0 ≤ᶠ[ae (volume.restrict (Ioc 0 b))]
        (fun t : ℝ => μ.real (ball 0 1) * shape E * t ^ (shape E - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (mul_nonneg measureReal_nonneg ha.le) (Real.rpow_nonneg ht.1.le _)
    rw [he, Measure.addHaar_closedBall μ _ (Real.sqrt_nonneg b)]
    unfold radialWeight
    rw [← ofReal_integral_eq_lintegral_ofReal h hn, integral_const_mul,
      ← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow ha.ne', sub_zero, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast hb, show (1/2 : ℝ) * Module.finrank ℝ E = shape E by
        unfold shape; ring]
    haveI := FiniteDimensional.proper ℝ E
    have e : μ.real (ball 0 1) * shape E * (b ^ shape E / shape E) =
        b ^ shape E * μ.real (ball 0 1) := by field_simp; ring
    rw [e, ENNReal.ofReal_mul (Real.rpow_nonneg hb _), Measure.real,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  · have he : (fun x : E => ‖x‖ ^ 2) ⁻¹' Iic b = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr (lt_of_lt_of_le (lt_of_not_ge hb) (sq_nonneg _))
    rw [he, measure_empty, Ioc_eq_empty_of_le (lt_of_not_ge hb).le, setLIntegral_empty]

private theorem radial_map :
    μ.map (fun x => ‖x‖ ^ 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (radialWeight μ) := by
  haveI := FiniteDimensional.proper ℝ E
  have hf (b : ℝ) : (μ.map (fun x => ‖x‖ ^ 2)) (Iic b) ≠ ⊤ := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    refine (lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top
      (μ := μ) (x := 0) (r := Real.sqrt |b|))).ne
    intro x hx
    rw [mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (abs_nonneg _)]
    exact le_trans hx (le_abs_self b)
  apply Measure.ext_of_Ioc'
  · intro a b _
    exact (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (lt_top_iff_ne_top.mpr (hf b))).ne
  intro a b hab
  rw [← Iic_diff_Iic, measure_diff (Iic_subset_Iic.mpr hab.le)
    measurableSet_Iic.nullMeasurableSet (hf a), measure_diff (Iic_subset_Iic.mpr hab.le)
    measurableSet_Iic.nullMeasurableSet (by rw [← radial_cdf]; exact hf a),
    radial_cdf, radial_cdf]


/-- A Gaussian with density proportional to exp(-‖x‖²) relative to additive Haar measure. -/
def gaussianDensity (x : E) :=
  Real.exp (-(‖x‖ ^ 2)) / (μ.real (ball 0 1) * shape E * Real.Gamma (shape E))

def gaussian := μ.withDensity (fun x => ENNReal.ofReal (gaussianDensity μ x))

omit [BorelSpace E] in
theorem constant_pos : 0 < μ.real (ball 0 1) * shape E * Real.Gamma (shape E) := by
  haveI := FiniteDimensional.proper ℝ E
  have h := shape_pos (E := E)
  exact mul_pos (mul_pos (ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne'
    measure_ball_lt_top.ne) h) (Real.Gamma_pos_of_pos h)

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem measurable_gaussianDensity : Measurable (gaussianDensity μ) := by
  unfold gaussianDensity
  fun_prop

/-- The squared norm of a Gaussian in any positive real dimension has unit-rate gamma law. -/
theorem gaussian_square : MeasurePreserving (fun x => ‖x‖ ^ 2) (gaussian μ) (law (shape E)) := by
  let f := fun x : E => ‖x‖ ^ 2
  let g := fun t : ℝ => ENNReal.ofReal (Real.exp (-t) /
    (μ.real (ball 0 1) * shape E * Real.Gamma (shape E)))
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hr : Measurable (radialWeight μ) := by unfold radialWeight; fun_prop
  have h : (gaussian μ).map f = (μ.map f).withDensity g := by
    ext s hs
    rw [Measure.map_apply hf hs, gaussian, withDensity_apply _ (hf hs),
      withDensity_apply _ hs, setLIntegral_map hs hg hf]
    rfl
  refine ⟨hf, h.trans ?_⟩
  unfold f
  rw [radial_map, ← withDensity_mul _ hr hg]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have ha := shape_pos (E := E)
  have hv : 0 < μ.real (ball 0 1) := by
    haveI := FiniteDimensional.proper ℝ E
    exact ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  simp only [Pi.mul_apply, radialWeight, density, g]
  rw [← ENNReal.ofReal_mul (mul_pos (mul_pos hv ha) (Real.rpow_pos_of_pos ht _)).le]
  congr 1
  have hγ := Real.Gamma_pos_of_pos ha
  field_simp
  ring

theorem gaussian_probability : IsProbabilityMeasure (gaussian μ) := by
  have h := gaussian_square μ
  haveI := probability (shape_pos (E := E))
  constructor
  have he := congrArg (fun ν : Measure ℝ => ν univ) h.map_eq
  simpa only [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ,
    measure_univ] using he


/-- Product density relative to product Haar measure. -/
theorem gaussian_pi (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι => gaussian μ) =
      (Measure.pi fun _ : ι => μ).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianDensity μ (x i))) := by
  haveI := FiniteDimensional.proper ℝ E
  haveI := gaussian_probability μ
  have hp (x : E) : 0 ≤ gaussianDensity μ x :=
    (div_pos (Real.exp_pos _) (constant_pos μ)).le
  have hi : Integrable (gaussianDensity μ) μ := by
    by_contra h
    have he : (∫ x, gaussianDensity μ x ∂μ) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
        (measurable_gaussianDensity μ).aestronglyMeasurable]
      have e := measure_univ (μ := gaussian μ)
      rw [gaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at e
      rw [e, ENNReal.toReal_one]
    rw [integral_undef h] at he
    exact zero_ne_one he
  letI : MeasureSpace E := { volume := μ }
  haveI : SigmaFinite (volume : Measure E) := inferInstanceAs (SigmaFinite μ)
  have hi' : Integrable (fun x : ι → E => ∏ i, gaussianDensity μ (x i))
      (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (f := fun _ : ι => gaussianDensity μ) (fun _ => hi)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi'.integrableOn
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun _ _ => hp _),
    ← integral_indicator (MeasurableSet.univ_pi hs)]
  have eq : (univ.pi s).indicator (fun x : ι → E => ∏ i, gaussianDensity μ (x i)) =
      fun x => ∏ i, (s i).indicator (gaussianDensity μ) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_not_mem hx]
      rw [mem_univ_pi] at hx
      obtain ⟨i,hi⟩ := not_forall.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)).symm
  rw [eq]
  change ENNReal.ofReal (∫ x : ι → E, ∏ i, (s i).indicator (gaussianDensity μ) (x i)) = _
  rw [integral_fintype_prod_eq_prod ι (E := fun _ => E)
    (fun i => (s i).indicator (gaussianDensity μ))]
  have hn (i : ι) : 0 ≤ ∫ x, (s i).indicator (gaussianDensity μ) x :=
    integral_nonneg fun x => indicator_nonneg (fun y _ => hp y) _
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i)]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_indicator (hs i), gaussian, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Filter.Eventually.of_forall hp)

end Gaussian

section Vectors

variable {𝕜 E ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]

def coordinates (b : OrthonormalBasis ι 𝕜 E) : E ≃L[𝕜] (ι → 𝕜) :=
  b.repr.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 𝕜 _)

variable (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι 𝕜 E)

def vector : Measure E :=
  (Measure.pi fun _ : ι => gaussian μ).map (coordinates b).symm

omit [FiniteDimensional 𝕜 E] in
theorem vector_probability : IsProbabilityMeasure (vector μ b) := by
  haveI := gaussian_probability μ
  haveI : ∀ _ : ι, IsProbabilityMeasure (gaussian μ) := fun _ => gaussian_probability μ
  exact isProbabilityMeasure_map (coordinates b).symm.continuous.measurable.aemeasurable

omit [FiniteDimensional 𝕜 E] [μ.IsAddHaarMeasure] in
theorem vector_coordinates :
    MeasurePreserving (coordinates b) (vector μ b) (Measure.pi fun _ : ι => gaussian μ) := by
  refine ⟨(coordinates b).continuous.measurable, ?_⟩
  rw [vector, Measure.map_map (coordinates b).continuous.measurable
    (coordinates b).symm.continuous.measurable,
    show (coordinates b) ∘ (coordinates b).symm = id from
      funext (coordinates b).apply_symm_apply, Measure.map_id]

omit [FiniteDimensional 𝕜 E] in
theorem vector_squares :
    MeasurePreserving (fun x : E => fun i => ‖@inner 𝕜 E _ (b i) x‖ ^ 2) (vector μ b)
      (Measure.pi fun _ : ι => law (shape 𝕜)) := by
  haveI := probability (shape_pos (E := 𝕜))
  have h := measurePreserving_pi (fun _ : ι => gaussian μ) (fun _ => law (shape 𝕜))
    (f := fun _ x => ‖x‖ ^ 2) (fun _ => gaussian_square μ)
  have e : (fun x : E => fun i => ‖@inner 𝕜 E _ (b i) x‖ ^ 2) =
      (fun x : ι → 𝕜 => fun i => ‖x i‖ ^ 2) ∘ coordinates b := by
    funext x i
    rw [← b.repr_apply_apply]
    rfl
  rw [e]
  exact h.comp (vector_coordinates μ b)

omit [FiniteDimensional 𝕜 E] in
private theorem radial_vector :
    vector μ b = ((Measure.pi fun _ : ι => μ).map (coordinates b).symm).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2)) /
        (μ.real (Metric.ball 0 1) * shape 𝕜 * Real.Gamma (shape 𝕜)) ^ Fintype.card ι)) := by
  ext s hs
  have hm := (coordinates b).symm.continuous.measurable
  rw [vector, gaussian_pi, Measure.map_apply hm hs, withDensity_apply _ (hm hs),
    withDensity_apply _ hs, setLIntegral_map hs (by fun_prop) hm]
  apply lintegral_congr_ae
  filter_upwards with x
  have he : ‖(coordinates b).symm x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [← b.repr_apply_apply]
    change ‖coordinates b ((coordinates b).symm x) i‖ ^ 2 = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [gaussianDensity, he, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, ← Real.exp_sum, Finset.sum_neg_distrib]


omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem haar_isometry (ν : Measure E) [ν.IsAddHaarMeasure] (u : E ≃ₗᵢ[𝕜] E) :
    ν.map u = ν := by
  haveI := FiniteDimensional.proper 𝕜 E
  haveI : (ν.map u).IsAddHaarMeasure := u.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  let K : TopologicalSpace.PositiveCompacts E :=
    ⟨⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩,
      (Metric.nonempty_ball.mpr zero_lt_one).mono Metric.ball_subset_interior_closedBall⟩
  have e : (ν.map u) K = ν K := by
    change (ν.map u) (Metric.closedBall 0 1) = ν (Metric.closedBall 0 1)
    rw [Measure.map_apply u.continuous.measurable measurableSet_closedBall]
    congr 1
    ext x
    simp [Metric.mem_closedBall]
  exact (Measure.addHaarMeasure_unique (ν.map u) K).trans
    (by rw [e]; exact (Measure.addHaarMeasure_unique ν K).symm)

theorem invariant (u : E ≃ₗᵢ[𝕜] E) : (vector μ b).map u = vector μ b := by
  haveI := FiniteDimensional.proper 𝕜 E
  let ν := (Measure.pi fun _ : ι => μ).map (coordinates b).symm
  haveI : ν.IsAddHaarMeasure := (coordinates b).symm.isAddHaarMeasure_map _
  let g := fun x : E => ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2)) /
    (μ.real (Metric.ball 0 1) * shape 𝕜 * Real.Gamma (shape 𝕜)) ^ Fintype.card ι)
  have hg : Measurable g := by unfold g; fun_prop
  rw [radial_vector]
  change (ν.withDensity g).map u = ν.withDensity g
  ext s hs
  rw [Measure.map_apply u.continuous.measurable hs, withDensity_apply _ (u.continuous.measurable hs),
    withDensity_apply _ hs]
  conv_rhs => rw [← haar_isometry ν u, setLIntegral_map hs hg u.continuous.measurable]
  simp only [g, LinearIsometryEquiv.norm_map]

end Vectors
end ProjectiveMomentLifting.GammaRatio
