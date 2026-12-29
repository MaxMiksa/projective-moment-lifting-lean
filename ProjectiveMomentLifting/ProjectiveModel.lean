import ProjectiveMomentLifting.Concrete
import ProjectiveMomentLifting.ListLaws

/-! A single Borel section and a simultaneous family of probability kernels
on ordered orthonormal frames. -/
noncomputable section
namespace ProjectiveMomentLifting.ProjectiveModel
open MeasureTheory ProbabilityTheory Borel Kernels Grouped OrbitLaw Haar

section Randomization
variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {g : X × Ω → Y} (hg : Measurable g)

def draw (hg : Measurable g) : Kernel X Y where
  toFun x := ν.map (fun u => g (x,u))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have he (x : X) : ν.map (fun u => g (x,u)) s =
        ∫⁻ u, s.indicator (fun _ => (1:ENNReal)) (g (x,u)) ∂ν := by
      rw [← lintegral_map (measurable_const.indicator hs)
        (show Measurable (fun u => g (x,u)) from hg.comp (measurable_const.prodMk measurable_id)),lintegral_indicator hs]
      simp
    simp_rw [he]
    exact Measurable.lintegral_prod_right ((measurable_const.indicator hs).comp hg)

instance draw_prob : IsMarkovKernel (draw ν hg) :=
  ⟨fun x => isProbabilityMeasure_map
    (hg.comp ((measurable_const (a := x)).prodMk measurable_id)).aemeasurable⟩

theorem draw_integral (x : X) (f : F Y) :
    (∫ y, value f y ∂draw ν hg x) = ∫ u, value f (g (x,u)) ∂ν :=
  integral_map (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable
    (measurable_value f).aestronglyMeasurable
end Randomization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E)

structure Chart (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [MeasurableSpace E] where
  a : E
  w : E
  ha : ‖a‖ = 1
  hw : ‖w‖ = 1
  ho : @inner 𝕜 E _ a w = 0
  r : E → E
  hm : Measurable r
  hu : ∀ y, ‖r y‖ = 1
  hs : ∀ y, ‖y‖ = 1 → ∃ c : 𝕜, ‖c‖ = 1 ∧ r y = c • y
  hp : ∀ c : 𝕜, ‖c‖ = 1 → ∀ y, r (c • y) = r y
  fixed : ∀ y, r (r y) = r y

include b in
theorem exists_chart : Nonempty (Chart 𝕜 E) := by
  have hd : 2 ≤ Module.finrank 𝕜 E := by rw [← Concrete.dimension b];have := p.valid;omega
  let i : Fin p.d := ⟨0,by have := p.valid;omega⟩
  obtain ⟨w,hw,ho⟩ := perpendicular hd (b.norm_eq_one i)
  obtain ⟨r,hm,hu,hs,hp⟩ := ray_section (𝕜 := 𝕜) (b.norm_eq_one i)
  have he (y : E) (hy : ‖y‖ = 1) : r (r y) = r y := by
    obtain ⟨z,hz,h⟩ := hs y hy
    exact (congrArg r h).trans (hp z hz y)
  refine ⟨b i,w,b.norm_eq_one i,hw,ho,r ∘ r,hm.comp hm,fun _ => hu _,
    fun y hy => ?_,fun z hz y => congrArg r (hp z hz y),fun y => ?_⟩
  · simp only [Function.comp_apply,he y hy]
    exact hs y hy
  · exact he _ (hu _ ) |>.trans (he _ (hu _))

variable (c : Chart 𝕜 E)
abbrev Rays := {x : E // c.r x = x}
abbrev Frames (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (d : ℕ) := {z : Fin d → E // Orthonormal 𝕜 z}
local notation "Y" => Frames 𝕜 E p.d
local notation "X" => Rays c

def project (y : E) : X := ⟨c.r y,c.fixed y⟩

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [BorelSpace E] in
theorem proj_meas : Measurable (project c) := c.hm.subtype_mk

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [BorelSpace E] in
theorem unit (x : X) : ‖x.val‖ = 1 := (congrArg norm x.property).symm.trans (c.hu _)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [BorelSpace E] in
theorem phase (f : F X) : Phase (value f ∘ project c) 𝕜 := by
  intro z hz y
  exact congrArg (value f) (Subtype.ext (c.hp z hz y))

def ray (i : Fin p.d) (v : Y) := project c (v.val i)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [BorelSpace E] in
theorem ray_meas (i : Fin p.d) : Measurable (ray c i) :=
  (proj_meas c).comp ((measurable_pi_apply i).comp measurable_subtype_coe)

open Classical in
def repair (v : Fin p.d → E) : Y :=
  if h : Orthonormal 𝕜 v then ⟨v,h⟩ else ⟨b,b.orthonormal⟩

omit [CompleteSpace E] in
theorem repair_meas : Measurable (repair b) := by
  classical
  letI := FiniteDimensional.proper 𝕜 E
  have hc : IsClosed {v : Fin p.d → E | Orthonormal 𝕜 v} := by
    simp only [orthonormal_iff_ite,Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have he : (fun v => (repair b v).val) =
      fun v => if Orthonormal 𝕜 v then v else ⇑b := by
    funext v; unfold repair; split <;> rfl
  have hm : Measurable (fun v => (repair b v).val) := by
    rw [he]
    exact Measurable.ite hc.measurableSet measurable_id measurable_const
  exact hm.subtype_mk

abbrev Noise := (Fin p.d → ℝ) × fixer 𝕜 c.a

def generate (z : X × Noise (p := p) c) : Y :=
  repair b (frameSample b c.a z.1.val z.2.1 z.2.2)

theorem generate_meas : Measurable (generate b c) :=
  (repair_meas b).comp ((frame_measurable b c.a).comp
    (((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

def mixed (q : ListLaws.Law p.d) : Kernel X Y :=
  draw (q.μ.prod (uniform (fixer 𝕜 c.a))) (generate_meas b c)

instance mixed_prob (q : ListLaws.Law p.d) : IsMarkovKernel (mixed b c q) := by
  unfold mixed
  infer_instance

def mean (f : F X) (x : X) (t : ℝ) :=
  ∫ y, value f (project c y) ∂latitude (𝕜 := 𝕜) c.a c.w x.val t

theorem statistics (f : F X) (x : X) :
    Measurable (mean c f x) ∧ (∀ t, |mean c f x t| ≤ ‖f‖) ∧ mean c f x 1 = value f x := by
  let v := rotation 𝕜 (c.ha.trans (unit c x).symm)
  let g := value f ∘ project c ∘ v.val
  have hm : Measurable (fun y => value f (project c y)) := (measurable_value f).comp (proj_meas c)
  have he : mean c f x = profile 𝕜 c.a c.w g := by
    funext t
    unfold mean latitude
    rw [integral_map (sample_fixed _ _ _ _).aemeasurable hm.aestronglyMeasurable]
    rfl
  rw [he]
  refine ⟨profile_measurable _ _ (hm.comp v.val.continuous.measurable),
    profile_bound _ _ (fun y => value_bound f _),?_⟩
  have h (u : fixer 𝕜 c.a) : g (u.val.val (meridian 𝕜 c.a c.w 1)) = value f x := by
    have hv : v.val c.a = x.val := rotation_self _
    simp only [g,Function.comp_apply,meridian,Real.sqrt_one,sub_self,Real.sqrt_zero,
      RCLike.ofReal_one,RCLike.ofReal_zero,zero_smul,one_smul,add_zero,
      show u.val.val c.a = c.a from u.property,hv]
    exact congrArg (value f) (Subtype.ext x.property)
  change (∫ u : fixer 𝕜 c.a, g (u.val.val (meridian 𝕜 c.a c.w 1))
    ∂uniform (fixer 𝕜 c.a)) = _
  simp [h]

def score (f : F X) : F Y := sumMap (ray (p := p) c) (ray_meas c) f

theorem column_sum (f : F X) (x : X) (q : Fin p.d → ℝ)
    (hn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
    (∫ u, value (score (p := p) c f) (generate b c (x,q,u)) ∂uniform (fixer 𝕜 c.a)) =
      ∑ i, mean c f x (q i) := by
  let g := value f ∘ project c
  have hm : Measurable g := (measurable_value f).comp (proj_meas c)
  have hi (i : Fin p.d) (_ : i ∈ Finset.univ) :
      Integrable (fun z => g (z i)) (frameLaw b c.a x.val q) :=
    bounded_integral (hm.comp (measurable_pi_apply i)) (fun _ => value_bound f _)
  calc
    _ = ∫ z, value (score (p := p) c f) (repair b z) ∂frameLaw b c.a x.val q :=
      (integral_map (frame_fixed b _ _ _).aemeasurable
        ((measurable_value _).comp (repair_meas b)).aestronglyMeasurable).symm
    _ = ∫ z, ∑ i, g (z i) ∂frameLaw b c.a x.val q := by
      apply integral_congr_ae
      filter_upwards [frame_support b c.ha (unit c x) hn hs] with z hz
      rw [score,sumMap_eval,repair,dif_pos hz.1]
      rfl
    _ = _ := by
      rw [integral_finset_sum _ hi]
      exact Finset.sum_congr rfl fun i _ =>
        column_integral b c.ha c.hw c.ho (unit c x) hn hs hm (phase c f) i

theorem mixture_sum (f : F X) (x : X) (q : ListLaws.Law p.d) :
    (∫ z, ∑ i, value f (ray c i z) ∂mixed b c q x) =
      ∫ t, ∑ i, mean c f x (t i) ∂q.μ := by
  let g := score (p := p) c f
  have he (z : Y) : ∑ i, value f (ray c i z) = value g z := (sumMap_eval _ _ _ _).symm
  have hm : Measurable (fun u => value g (generate b c (x,u))) :=
    (measurable_value g).comp ((generate_meas b c).comp (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun u => value g (generate b c (x,u)))
      (q.μ.prod (uniform (fixer 𝕜 c.a))) :=
    bounded_integral hm (fun _ => value_bound g _)
  simp_rw [he]
  rw [mixed,draw_integral,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [q.support] with t ht
  exact column_sum b c f x t ht.1 ht.2

end ProjectiveMomentLifting.ProjectiveModel
