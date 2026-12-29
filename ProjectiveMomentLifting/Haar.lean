import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace ProjectiveMomentLifting.Haar
open MeasureTheory TopologicalSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]
local notation "G" => unitary (E →L[𝕜] E)

instance topologyGroup : IsTopologicalGroup G where
  continuous_mul := (continuous_subtype_val.comp continuous_fst |>.mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := continuous_subtype_val.star.subtype_mk _

instance compactGroup : CompactSpace G := by
  letI := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  apply isCompact_iff_compactSpace.mp
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)
  · apply (Metric.isBounded_iff_subset_closedBall 0).mpr
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact u.opNorm_le_bound zero_le_one (fun x => by
      rw [u.norm_map_of_mem_unitary hu, one_mul])

section Compact
variable (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]

def whole : PositiveCompacts H :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def uniform := Measure.haarMeasure (whole H)

instance probability : IsProbabilityMeasure (uniform H) :=
  ⟨Measure.haarMeasure_self (K₀ := whole H)⟩

instance left : (uniform H).IsMulLeftInvariant := by unfold uniform; infer_instance

instance right : (uniform H).IsMulRightInvariant := by
  constructor
  intro g
  haveI : IsProbabilityMeasure ((uniform H).map (· * g)) :=
    isProbabilityMeasure_map (measurable_id.mul measurable_const).aemeasurable
  apply Eq.symm
  apply (Measure.haarMeasure_eq_iff (whole H) _).mpr
  exact measure_univ
end Compact

open scoped ComplexConjugate
local notation "ip" => @inner 𝕜 E _

variable (𝕜) in
def turn (x y : E) : E →ₗ[𝕜] E where
  toFun z := z - (ip (x-y) z / ip (x-y) x) • (x-y)
  map_add' u v := by simp [inner_add_right, add_div, add_smul]; abel
  map_smul' c u := by simp [inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem relation {x y : E} (h : ‖x‖ = ‖y‖) :
    ip (x-y) (x-y) = ip (x-y) x + conj (ip (x-y) x) := by
  rw [inner_conj_symm, inner_sub_right, inner_sub_left, inner_sub_left, inner_sub_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h]
  ring

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem turn_inner {x y : E} (h : ‖x‖ = ‖y‖) (u v : E) :
    ip (turn 𝕜 x y u) (turn 𝕜 x y v) = ip u v := by
  simp only [turn, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : ip (x-y) x = 0
  · simp [ha]
  rw [inner_sub_left, inner_sub_right, inner_smul_right, inner_smul_left,
    inner_sub_right _ v, inner_smul_right, relation h, map_div₀, ← inner_conj_symm u (x-y)]
  have hb : conj (ip (x-y) x) ≠ 0 := fun he => ha ((map_eq_zero_iff _ (starRingEnd 𝕜).injective).mp he)
  exact (show ∀ a b c d e : 𝕜, a ≠ 0 → b ≠ 0 →
    e - c / a * d - d / b * (c - c / a * (a + b)) = e from by
      intros; field_simp; ring) _ _ _ _ _ ha hb

variable (𝕜) in
def rotation {x y : E} (h : ‖x‖ = ‖y‖) : G :=
  let f := (turn 𝕜 x y).isometryOfInner (turn_inner h)
  unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.ofSurjective f
    (LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective))

theorem rotation_apply {x y : E} (h : ‖x‖ = ‖y‖) (z : E) :
    (rotation 𝕜 h).val z = z - (ip (x-y) z / ip (x-y) x) • (x-y) := rfl

theorem rotation_self {x y : E} (h : ‖x‖ = ‖y‖) : (rotation 𝕜 h).val x = y := by
  rw [rotation_apply]
  by_cases ha : ip (x-y) x = 0
  · have he := relation (𝕜 := 𝕜) h
    rw [ha,map_zero,add_zero,inner_self_eq_zero] at he
    simp [sub_eq_zero.mp he]
  simp [div_self ha]


variable (𝕜) in
def fixer (x : E) : Subgroup G where
  carrier := {u | u.val x = x}
  one_mem' := rfl
  mul_mem' := by
    intro u v hu hv
    change u.val (v.val x) = x
    rw [show v.val x = x from hv]
    exact hu
  inv_mem' := by
    intro u hu
    change (u⁻¹).val x = x
    calc
      _ = (u⁻¹ * u).val x := congrArg (fun z => (u⁻¹).val z) (Eq.symm hu)
      _ = x := by rw [inv_mul_cancel]; rfl

instance compactFixer (x : E) : CompactSpace (fixer 𝕜 x) :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact
    (isClosed_eq (continuous_subtype_val.clm_apply continuous_const) continuous_const))

scoped instance groupMeasurable : MeasurableSpace G := borel _
scoped instance groupBorel : BorelSpace G := ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E]

variable (𝕜) in
def sphere (x : E) : Measure E := (uniform G).map (fun u => u.val x)

omit [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] in
theorem eval_cont (x : E) : Continuous (fun u : G => u.val x) :=
  continuous_subtype_val.clm_apply continuous_const

instance sphere_probability (x : E) : IsProbabilityMeasure (sphere 𝕜 x) :=
  isProbabilityMeasure_map (eval_cont x).measurable.aemeasurable

theorem support {x : E} (hx : ‖x‖ = 1) : ∀ᵐ y ∂sphere 𝕜 x, ‖y‖ = 1 :=
  ae_map_iff (eval_cont x).measurable.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet |>.mpr
    (Filter.Eventually.of_forall fun u => (unitary.norm_map u x).trans hx)

theorem invariant (x : E) (u : G) : (sphere 𝕜 x).map u.val = sphere 𝕜 x := by
  unfold sphere
  rw [Measure.map_map u.val.continuous.measurable (eval_cont x).measurable]
  calc
    _ = ((uniform G).map (u * ·)).map (fun v => v.val x) := by
      rw [Measure.map_map (eval_cont x).measurable (show Measurable (u * ·) from measurable_const.mul measurable_id)]
      rfl
    _ = _ := by rw [map_mul_left_eq_self]

theorem independent {x y : E} (h : ‖x‖ = ‖y‖) : sphere 𝕜 y = sphere 𝕜 x := by
  let u := rotation 𝕜 h
  calc
    _ = ((uniform G).map (· * u)).map (fun v => v.val x) := by
      rw [Measure.map_map (eval_cont x).measurable (show Measurable (· * u) from measurable_id.mul measurable_const)]
      change _ = Measure.map (fun v : G => v.val (u.val x)) _
      rw [show u.val x = y from rotation_self h]
      rfl
    _ = _ := by rw [map_mul_right_eq_self]; rfl


scoped instance fixerMeasurable (x : E) : MeasurableSpace (fixer 𝕜 x) := borel _
scoped instance fixerBorel (x : E) : BorelSpace (fixer 𝕜 x) := ⟨rfl⟩

section
omit [MeasurableSpace E] [BorelSpace E]
variable (𝕜) in
def average (x : E) (f : E → ℝ) (y : E) : ℝ :=
  ∫ u : fixer 𝕜 x, f (u.val.val y) ∂uniform (fixer 𝕜 x)

theorem average_fixed (x : E) (f : E → ℝ) : average 𝕜 x f x = f x := by
  unfold average
  have h (u : fixer 𝕜 x) : u.val.val x = x := u.property
  simp [h]

theorem average_translate (x : E) (f : E → ℝ) (y : E) (v : fixer 𝕜 x) :
    average 𝕜 x f (v.val.val y) = average 𝕜 x f y :=
  integral_mul_right_eq_self (μ := uniform (fixer 𝕜 x))
    (fun u : fixer 𝕜 x => f (u.val.val y)) v

def Phase (f : E → ℝ) (𝕜 : Type*) [RCLike 𝕜] [Module 𝕜 E] :=
  ∀ (c : 𝕜), ‖c‖ = 1 → ∀ y, f (c • y) = f y

theorem same_latitude (x : E) {f : E → ℝ} (hf : Phase f 𝕜)
    {y z : E} (hn : ‖y‖ = ‖z‖) (ht : ‖ip x y‖^2 = ‖ip x z‖^2) :
    average 𝕜 x f y = average 𝕜 x f z := by
  have he : ‖ip x y‖ = ‖ip x z‖ := by nlinarith [norm_nonneg (ip x y),norm_nonneg (ip x z)]
  obtain ⟨c,hc,hc'⟩ : ∃ c : 𝕜, ‖c‖ = 1 ∧ ip x y = c * ip x z := by
    by_cases hz : ip x z = 0
    · rw [hz,norm_zero,norm_eq_zero] at he
      exact ⟨1,norm_one,by rw [hz,he,mul_zero]⟩
    exact ⟨_,by rw [norm_div,he,div_self (norm_ne_zero_iff.mpr hz)],(div_mul_cancel₀ _ hz).symm⟩
  have hn' : ‖y‖ = ‖c • z‖ := by rw [norm_smul,hc,one_mul,hn]
  have hi : ip (y - c • z) x = 0 := by
    rw [← inner_conj_symm, inner_sub_right, inner_smul_right, hc', sub_self,map_zero]
  let v : fixer 𝕜 x := ⟨rotation 𝕜 hn',by
    change (rotation 𝕜 hn').val x = x
    rw [rotation_apply,hi,zero_div,zero_smul,sub_zero]⟩
  rw [← average_translate x f y v, show v.val.val y = c • z from rotation_self hn']
  unfold average
  simp_rw [map_smul, hf c hc]
end

variable (𝕜) in
def height (x y : E) := ‖ip x y‖ ^ 2

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem height_cont (x : E) : Continuous (height 𝕜 x) :=
  (continuous_const.inner continuous_id).norm.pow 2

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem height_mem {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    height 𝕜 x y ∈ Set.Icc (0:ℝ) 1 := by
  have h := norm_inner_le_norm (𝕜 := 𝕜) x y
  rw [hx,hy,one_mul] at h
  exact ⟨sq_nonneg _,by unfold height; nlinarith [norm_nonneg (ip x y)]⟩

variable (𝕜) in
def meridian (x w : E) (t : ℝ) : E :=
  (Real.sqrt t : 𝕜) • x + (Real.sqrt (1-t) : 𝕜) • w

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem meridian_cont (x w : E) : Continuous (meridian 𝕜 x w) := by
  unfold meridian
  fun_prop

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem meridian_spec {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖meridian 𝕜 x w t‖ = 1 ∧ height 𝕜 x (meridian 𝕜 x w t) = t := by
  constructor
  · have h : ‖meridian 𝕜 x w t‖ ^ 2 = 1 := by
      rw [meridian,norm_add_sq (𝕜 := 𝕜),inner_smul_left,inner_smul_right,ho]
      simp [norm_smul,hx,hw,Real.sq_sqrt ht.1,Real.sq_sqrt (sub_nonneg.mpr ht.2)]
    nlinarith [norm_nonneg (meridian 𝕜 x w t)]
  · simp [height,meridian,inner_add_right,inner_smul_right,ho,inner_self_eq_norm_sq_to_K,
      hx,Real.sq_sqrt ht.1]

variable (𝕜) in
def profile (x w : E) (f : E → ℝ) (t : ℝ) :=
  average 𝕜 x f (meridian 𝕜 x w t)

omit [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] in
theorem action_cont (x : E) :
    Continuous (fun p : E × fixer 𝕜 x => p.2.val.val p.1) :=
  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).clm_apply
    continuous_fst

theorem average_measurable (x : E) {f : E → ℝ} (hf : Measurable f) :
    Measurable (average 𝕜 x f) :=
  StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f := fun y (u : fixer 𝕜 x) => f (u.val.val y))
    (hf.comp (action_cont x).measurable).stronglyMeasurable)

theorem profile_measurable (x w : E) {f : E → ℝ} (hf : Measurable f) :
    Measurable (profile 𝕜 x w f) :=
  (average_measurable x hf).comp (meridian_cont x w).measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem profile_bound (x w : E) {f : E → ℝ} {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (t : ℝ) : |profile 𝕜 x w f t| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := uniform (fixer 𝕜 x))
    (f := fun u : fixer 𝕜 x => f (u.val.val (meridian 𝕜 x w t))) (C := C)
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; apply hb)
  simpa [profile,average] using h

omit [MeasurableSpace E] [BorelSpace E] in
theorem profile_eq {x w y : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hy : ‖y‖ = 1) :
    profile 𝕜 x w f (height 𝕜 x y) = average 𝕜 x f y := by
  obtain ⟨hn,ht⟩ := meridian_spec hx hw ho (height_mem (𝕜 := 𝕜) hx hy)
  exact same_latitude x hp (hn.trans hy.symm) ht

theorem average_integral (x a : E) {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (∫ y, average 𝕜 x f y ∂sphere 𝕜 a) = ∫ y, f y ∂sphere 𝕜 a := by
  have hi : Integrable (Function.uncurry (fun y (u : fixer 𝕜 x) => f (u.val.val y)))
      ((sphere 𝕜 a).prod (uniform (fixer 𝕜 x))) :=
    (integrable_const C).mono' (hf.comp (action_cont x).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hb _)
  unfold average
  rw [integral_integral_swap hi]
  have he (u : fixer 𝕜 x) :
      (∫ y, f (u.val.val y) ∂sphere 𝕜 a) = ∫ y, f y ∂sphere 𝕜 a := by
    rw [← integral_map u.val.val.continuous.measurable.aemeasurable hf.aestronglyMeasurable,
      invariant]
  simp_rw [he]
  simp

theorem disintegrate {x w a : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    (ha : ‖a‖ = 1) {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) {b : ℝ → ℝ} (hm : Measurable b)
    {B : ℝ} (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ B) :
    (∫ t, b t * profile 𝕜 x w f t ∂(sphere 𝕜 a).map (height 𝕜 x)) =
    ∫ y, b (height 𝕜 x y) * f y ∂sphere 𝕜 a := by
  let k := fun y => if ‖y‖ = 1 then b (height 𝕜 x y) * f y else 0
  have hk : Measurable k := Measurable.ite
    (isClosed_eq continuous_norm continuous_const).measurableSet
    ((hm.comp (height_cont x).measurable).mul hf) measurable_const
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb x)
  have hB' : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  have hk' (y) : |k y| ≤ B*C := by
    unfold k
    split
    next hy =>
      rw [abs_mul]
      exact mul_le_mul (hB _ (height_mem (𝕜 := 𝕜) hx hy)) (hb y) (abs_nonneg _) hB'
    next => rw [abs_zero]; exact mul_nonneg hB' hc
  rw [integral_map (height_cont x).measurable.aemeasurable
    (hm.mul (profile_measurable x w hf)).aestronglyMeasurable]
  refine Eq.trans ?_ ((average_integral (𝕜 := 𝕜) x a hk hk').trans ?_)
  · apply integral_congr_ae
    filter_upwards [support (𝕜 := 𝕜) ha] with y hy
    rw [profile_eq hx hw ho hp hy, average, average, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    have he : height 𝕜 x (u.val.val y) = height 𝕜 x y := by
      unfold height
      rw [← unitary.inner_map_map u.val x y,show u.val.val x = x from u.property]
    simp [k,unitary.norm_map,hy,he]
  · apply integral_congr_ae
    filter_upwards [support (𝕜 := 𝕜) ha] with y hy
    simp [k,hy]

theorem unique_sphere {a : E} (ha : ‖a‖ = 1) {μ : Measure E} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ y ∂μ, ‖y‖ = 1) (hi : ∀ u : G, μ.map u.val = μ) :
    μ = sphere 𝕜 a := by
  ext s h
  let f := s.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator h
  have hm : Continuous (fun p : E × G => p.2.val p.1) :=
    (continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst
  have hint : Integrable (Function.uncurry (fun y (u : G) => f (u.val y)))
      (μ.prod (uniform G)) := by
    refine (integrable_const (1:ℝ)).mono' (hf.comp hm.measurable).aestronglyMeasurable ?_
    filter_upwards with p
    simp only [Function.uncurry,f,Set.indicator]
    split <;> simp
  have he (u : G) : (∫ y, f (u.val y) ∂μ) = ∫ y, f y ∂μ := by
    rw [← integral_map u.val.continuous.measurable.aemeasurable hf.aestronglyMeasurable,hi]
  have eq : (∫ y, f y ∂sphere 𝕜 a) = ∫ y, f y ∂μ := by
    refine Eq.trans ?_ ((integral_integral_swap hint).trans ?_)
    · conv_lhs => rw [show (∫ y, f y ∂sphere 𝕜 a) = ∫ _ : E, (∫ y, f y ∂sphere 𝕜 a) ∂μ by simp]
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      rw [← independent (𝕜 := 𝕜) (ha.trans hy.symm),sphere,
        integral_map (eval_cont y).measurable.aemeasurable hf.aestronglyMeasurable]
    · simp_rw [he]
      simp
  simp [f,integral_indicator h] at eq
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s)
    (measure_ne_top (sphere 𝕜 a) s) |>.mp eq.symm


section Radial
omit [CompleteSpace E] in
theorem volume_invariant (m : Measure E) [m.IsAddHaarMeasure] (e : E ≃ₗᵢ[𝕜] E) :
    m.map e = m := by
  letI := FiniteDimensional.proper 𝕜 E
  haveI : (m.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map m
  let K : PositiveCompacts E := ⟨⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩,
    (Metric.nonempty_ball.mpr zero_lt_one).mono
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)⟩
  have he : e ⁻¹' (K : Set E) = K := by
    ext x
    simp [K,Metric.mem_closedBall]
  calc
    _ = (m.map e) K • Measure.addHaarMeasure K := Measure.addHaarMeasure_unique _ _
    _ = m K • Measure.addHaarMeasure K := by rw [Measure.map_apply e.continuous.measurable
      K.isCompact.measurableSet,he]
    _ = m := (Measure.addHaarMeasure_unique _ _).symm

omit [CompleteSpace E] in
theorem radial_invariant (m : Measure E) [m.IsAddHaarMeasure] {ρ : ℝ → ENNReal}
    (hρ : Measurable ρ) (e : E ≃ₗᵢ[𝕜] E) :
    (m.withDensity (fun y => ρ ‖y‖)).map e = m.withDensity (fun y => ρ ‖y‖) := by
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs,
    withDensity_apply _ (e.continuous.measurable hs),withDensity_apply _ hs,
    ← lintegral_indicator (e.continuous.measurable hs),← lintegral_indicator hs]
  have he := lintegral_map ((hρ.comp measurable_norm).indicator hs) e.continuous.measurable
    (μ := m)
  rw [volume_invariant] at he
  simp only [Function.comp_def] at he
  rw [he]
  apply lintegral_congr
  intro y
  by_cases h : e y ∈ s <;> simp [h]

variable (𝕜) in
def direction (y : E) : E := ((‖y‖ : 𝕜)⁻¹) • y

omit [CompleteSpace E] in
theorem direction_measurable : Measurable (direction 𝕜 (E := E)) := by
  letI := FiniteDimensional.proper 𝕜 E
  letI := borel 𝕜
  letI : BorelSpace 𝕜 := ⟨rfl⟩
  exact (RCLike.continuous_ofReal.measurable.comp measurable_norm).inv.smul measurable_id

theorem direction_law {a : E} (ha : ‖a‖ = 1) {m : Measure E} [IsProbabilityMeasure m]
    (hz : ∀ᵐ y ∂m, y ≠ 0) (hi : ∀ e : E ≃ₗᵢ[𝕜] E, m.map e = m) :
    m.map (direction 𝕜) = sphere 𝕜 a := by
  have hm := direction_measurable (𝕜 := 𝕜) (E := E)
  haveI := isProbabilityMeasure_map (μ := m) hm.aemeasurable
  apply unique_sphere ha
  · rw [ae_map_iff hm.aemeasurable (isClosed_eq continuous_norm continuous_const).measurableSet]
    filter_upwards [hz] with y hy
    simp [direction,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · intro u
    let e := unitary.linearIsometryEquiv u
    have he : u.val ∘ direction 𝕜 = direction 𝕜 ∘ e := by
      funext y
      simp only [Function.comp_apply,direction,map_smul,e.norm_map]
      rfl
    rw [Measure.map_map u.val.continuous.measurable hm,he,
      ← Measure.map_map hm e.continuous.measurable, hi]
end Radial
end ProjectiveMomentLifting.Haar
