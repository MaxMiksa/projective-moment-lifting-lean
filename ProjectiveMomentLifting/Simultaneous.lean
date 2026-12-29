import ProjectiveMomentLifting.ProjectiveModel

/-! Realization of the simultaneous orbit identities on the ray section. -/
noncomputable section
namespace ProjectiveMomentLifting.ProjectiveModel
open MeasureTheory ProbabilityTheory Borel Kernels Grouped OrbitLaw Haar
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "Y" => Frames 𝕜 E p.d
local notation "X" => Rays c
local notation "G" => unitary (E →L[𝕜] E)

def rotate (u : G) : Y := ⟨_,rotate_basis b.orthonormal u⟩

omit [FiniteDimensional 𝕜 E] in
theorem rotate_meas : Measurable (rotate b) :=
  (measurable_pi_lambda (fun u : G => fun i => u.val (b i))
    (fun i => (eval_cont (b i)).measurable)).subtype_mk

def isotropic : Measure X := (sphere 𝕜 c.a).map (project c)

instance iso_prob : IsProbabilityMeasure (isotropic c) :=
  isProbabilityMeasure_map (proj_meas c).aemeasurable

theorem rotate_sum (f : F X) :
    (∫ z, ∑ i, value f (ray c i z) ∂(uniform G).map (rotate b)) =
      p.d * ∫ y, value f y ∂isotropic c := by
  let g := value f ∘ project c
  have hm : Measurable g := (measurable_value f).comp (proj_meas c)
  have hs : Measurable (fun z : Y => ∑ i, value f (ray c i z)) :=
    Finset.measurable_sum _ fun i _ => (measurable_value f).comp (ray_meas c i)
  rw [integral_map (rotate_meas b).aemeasurable hs.aestronglyMeasurable,isotropic,
    integral_map (proj_meas c).aemeasurable (measurable_value f).aestronglyMeasurable]
  change (∫ u : G, ∑ i, g (u.val (b i)) ∂uniform G) = p.d * ∫ y, g y ∂sphere 𝕜 c.a
  have hi (i : Fin p.d) (_ : i ∈ Finset.univ) :
      Integrable (fun u : G => g (u.val (b i))) (uniform G) :=
    bounded_integral (hm.comp (eval_cont _).measurable) (fun _ => value_bound f _)
  have he (i : Fin p.d) :
      (∫ u : G, g (u.val (b i)) ∂uniform G) = ∫ y, g y ∂sphere 𝕜 c.a := by
    rw [← Haar.independent (𝕜 := 𝕜) (c.ha.trans (b.norm_eq_one i).symm),sphere,
      integral_map (eval_cont _).measurable.aemeasurable hm.aestronglyMeasurable]
  rw [integral_finset_sum _ hi]
  simp [he]

def feature (j : Coordinates.Index p) : F X :=
  pull ((Concrete.restrict_measurable b).comp (measurable_subtype_coe (p := fun x => c.r x = x)))
    (Coordinates.feature b j)

theorem overlap_height (x y : X) :
    overlap (feature b c) x y = height 𝕜 x.val y.val := by
  change overlap (Coordinates.feature b) (Concrete.restrictUnit b x.val)
    (Concrete.restrictUnit b y.val) = _
  rw [Coordinates.overlap_eq,Concrete.on_unit _ _ (unit c x),Concrete.on_unit _ _ (unit c y)]
  rfl

theorem moments (hn : GammaRatio.shape 𝕜 = p.a) (f : F X) (x : X) :
    (∫ t, mean c f x t ∂Beta.base p.d p.a) = (∫ y, value f y ∂isotropic c) ∧
    (∫ t, t * mean c f x t ∂Beta.base p.d p.a) =
      (∫ y, overlap (feature b c) x y * value f y ∂isotropic c) := by
  have hd : 2 ≤ Module.finrank 𝕜 E := by rw [← Concrete.dimension b];have := p.valid;omega
  have aux (u : ℝ → ℝ) := latitude_disintegration (b := u) (n := p.n) hd hn c.ha c.hw c.ho (unit c x)
    ((measurable_value f).comp (proj_meas c)) (phase c f) (fun _ => value_bound f _)
  rw [← Concrete.dimension b] at aux
  constructor
  · rw [isotropic,integral_map (proj_meas c).aemeasurable
      (measurable_value f).aestronglyMeasurable]
    simpa only [one_mul,mean,Function.comp_apply,Plan.a] using
      aux (fun _ => 1) (measurable_const (a := (1:ℝ))) (B := 1) (by simp)
  · have hi : Measurable (fun y => overlap (feature b c) x y * value f y) :=
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul
        (measurable_value (feature b c i)))).mul (measurable_value _)
    rw [isotropic,integral_map (proj_meas c).aemeasurable hi.aestronglyMeasurable]
    refine (aux id measurable_id (B := 1) (fun t ht => ?_)).trans ?_
    · rw [id_eq,abs_of_nonneg ht.1]; exact ht.2
    · apply integral_congr_ae
      filter_upwards [Haar.support (𝕜 := 𝕜) c.ha] with y hy
      rw [overlap_height]
      exact congrArg (· * value f (project c y)) (section_height c.hs x.val hy).symm

def realization (hn : GammaRatio.shape 𝕜 = p.a) :
    Orbit p (feature b c) (ray c) where
  measurable := ray_meas c
  μ := isotropic c
  prob := inferInstance
  A := mixed b c (ListLaws.first ⟨0,by have := p.valid;omega⟩)
  B := mixed b c (ListLaws.groups p)
  H := Kernel.const X ((uniform G).map (rotate b))
  axial := inferInstance
  mixture := inferInstance
  invariant := by
    haveI : IsProbabilityMeasure ((uniform G).map (rotate b)) :=
      isProbabilityMeasure_map (rotate_meas b).aemeasurable
    infer_instance
  independent := fun g => ⟨∫ y, value g y ∂(uniform G).map (rotate b),fun _ => rfl⟩
  haar := fun f _ => rotate_sum b c f
  orbit := by
    intro f x
    obtain ⟨hm,hb,h₁⟩ := statistics c f x
    obtain ⟨h₀,ht⟩ := moments b c hn f x
    refine ⟨mean c f x,hm,fun t _ => hb t,h₀,ht,?_,?_⟩
    · rw [mixture_sum,ListLaws.first_mean,h₁]
    · rw [mixture_sum,ListLaws.groups_mean p hm (fun t _ => hb t)]

theorem right_inverse (hn : GammaRatio.shape 𝕜 = p.a) :
    Selection.selection (momentSpace (feature b c)) (sumMap (ray (p := p) c) (ray_meas c)) (1+p.L) ∧
    Selection.selection (momentSpace (feature b c)) (sumMap (ray (p := p) c) (ray_meas c)) 4 :=
  (realization b c hn).right_inverse

theorem simultaneous (hn : GammaRatio.shape 𝕜 = p.a) :
    ∃ s : Chart 𝕜 E, Selection.selection (momentSpace (feature b s))
      (sumMap (ray (p := p) s) (ray_meas s)) 4 :=
  let s := Classical.choice (exists_chart b)
  ⟨s,(right_inverse b s hn).2⟩

end ProjectiveMomentLifting.ProjectiveModel
