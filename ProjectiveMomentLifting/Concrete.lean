import ProjectiveMomentLifting.Families
import ProjectiveMomentLifting.Pointwise

noncomputable section
namespace ProjectiveMomentLifting.Concrete
open MeasureTheory Borel Measured Realized Kernels Grouped Coordinates
open scoped InnerProductSpace Haar
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
  (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "X" => Coordinates.Unit E
local notation "G" => unitary (E →L[𝕜] E)

open Classical in
def restrictUnit (x : E) : X :=
  if h : ‖x‖ = 1 then ⟨x,h⟩ else (columns b).axis

theorem on_unit (x : E) (hx : ‖x‖ = 1) : restrictUnit b x = ⟨x,hx⟩ := dif_pos hx

theorem on_vec (x : X) : restrictUnit b (vec x) = x := on_unit b _ (norm_vec x)

theorem restrict_measurable [MeasurableSpace E] [BorelSpace E] : Measurable (restrictUnit b) := by
  letI := FiniteDimensional.proper 𝕜 E
  have hm : Measurable (fun x => vec (restrictUnit b x)) := by
    have he : (fun x => vec (restrictUnit b x)) =
        fun x => if ‖x‖ = 1 then x else vec (columns b).axis := by
      funext x
      unfold restrictUnit
      split <;> rfl
    rw [he]
    exact Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
      measurable_id measurable_const
  let A : Set E := {x | ‖x‖ = 1}
  have h : Measurable (fun x => (⟨vec (restrictUnit b x),norm_vec _⟩ : A)) :=
    hm.subtype_mk
  rw [BorelSpace.measurable_eq (α := A)] at h
  exact h

def S (g : F X) := sumMap (col b) (fun i => (col_cont b i).measurable) g

include b in
theorem dimension : p.d = Module.finrank 𝕜 E := by
  simpa using (Module.finrank_eq_card_basis b.toBasis).symm

theorem frames (g : F X) :
    Positive.Frames 𝕜 (Fin (Module.finrank 𝕜 E)) (value g ∘ restrictUnit b) 0 ‖S b g‖ := by
  rw [← dimension b]
  letI : Nonempty (Fin p.d) := ⟨⟨0,hd p⟩⟩
  intro u hu
  have hs := hu.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,dimension b])
  let c := OrthonormalBasis.mk hu hs.ge
  let l := b.repr.trans c.repr.symm
  let v : G := unitary.linearIsometryEquiv.symm l
  have he (i) : restrictUnit b (u i) = col b i v := by
    rw [on_unit b _ (hu.1 i)]
    apply Subtype.ext
    change u i = l (b i)
    rw [← show ⇑c = u from OrthonormalBasis.coe_mk _ _]
    apply c.repr.injective
    simp [l]
  have h := value_bound (S b g) v
  rw [Real.norm_eq_abs, S, sumMap_eval] at h
  simp only [Function.comp_apply,he,sub_zero]
  exact h


theorem reduction (hn : GammaRatio.shape 𝕜 = p.a) (g : F X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      |(p.d:ℝ)*(∫ y, value g y ∂μ)| ≤ ‖S b g‖ ∧
      ∀ x, |value g x - (p.d:ℝ)*(((p.d:ℝ)*p.a+1)*
        (∫ y, overlap (feature b) x y * value g y ∂μ) -
        p.a*(∫ y, value g y ∂μ))| ≤ 2*p.L*‖S b g‖ := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let f := value g ∘ restrictUnit b
  have hf : Sphere.OnSphere f := by
    change @Measurable X ℝ (borel X) _ (fun x => value g (restrictUnit b (vec x)))
    simp_rw [on_vec]
    exact measurable_value g
  have hb (x : E) (_ : ‖x‖ = 1) : |f x| ≤ ‖g‖ := value_bound g _
  obtain ⟨μ,hμ,hs,hm,h⟩ := Pointwise.unpinned (dimension b) hn hf hb (frames b g)
  have hr := restrict_measurable b
  refine ⟨μ.map (restrictUnit b), isProbabilityMeasure_map hr.aemeasurable, ?_, fun x => ?_⟩
  · rw [integral_map hr.aemeasurable (measurable_value g).aestronglyMeasurable]
    exact hm
  · have hi : Measurable (fun y => overlap (feature b) x y * value g y) :=
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul
        (measurable_value (feature b i)))).mul (measurable_value _)
    have e : (∫ y, overlap (feature b) x (restrictUnit b y) * value g (restrictUnit b y) ∂μ) =
        ∫ y, Haar.height 𝕜 (vec x) y * f y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      rw [overlap_eq,show vec (restrictUnit b y) = y by rw [on_unit b y hy];rfl]
      rfl
    rw [integral_map hr.aemeasurable hi.aestronglyMeasurable,e,
      integral_map hr.aemeasurable (measurable_value g).aestronglyMeasurable]
    have hx := h (vec x) (norm_vec _)
    rw [show f (vec x) = value g x from congrArg (value g) (on_vec b x)] at hx
    exact hx

theorem integrate_projection {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Z →L[ℝ] ℝ) (g u v : Z) (d a m : ℝ) (hu : d * L u = m) (hv : L v = 1) :
    d * L (g - d • ((d*a+1) • u - (a*m) • v)) = d * L g - d*m := by
  simp only [map_sub,map_smul,hv,smul_eq_mul]
  linear_combination -d*(d*a+1)*hu

theorem estimate (hn : GammaRatio.shape 𝕜 = p.a) (a : Iso p.d (feature b)) (g : F X) :
    |(p.d:ℝ) * expectation a.law g| ≤ ((p.d:ℝ)*(2*p.L)+1) * ‖S b g‖ := by
  obtain ⟨μ,hμ,hm,h⟩ := reduction b hn g
  let m := ∫ y, value g y ∂μ
  let u := weighted μ (feature b) g
  let q := g - (p.d:ℝ) • ((((p.d:ℝ)*p.a+1):ℝ) • u - (p.a*m) • one X)
  have hq : ‖q‖ ≤ 2*p.L*‖S b g‖ := by
    apply uniform_bound _ (by have := zero_le_one.trans p.bounds.1; positivity)
    intro x
    change ‖value g x - (p.d:ℝ)*(((p.d:ℝ)*p.a+1)*value u x - p.a*m*1)‖ ≤ _
    rw [Real.norm_eq_abs,mul_one,weighted_eval]
    exact h x
  have he : ‖expectation a.law q‖ ≤ ‖q‖ := by
    have t := norm_integral_le_of_norm_le_const (μ := a.law) (f := value q)
      (C := ‖q‖) (Filter.Eventually.of_forall fun y => value_bound q y)
    simpa [Measure.real] using t
  have hl := he.trans hq
  have hd := Nat.cast_nonneg (α := ℝ) p.d
  have ht : (p.d:ℝ)*expectation a.law q = p.d*expectation a.law g - p.d*m := by
    exact integrate_projection (Z := F X) (expectation a.law) g u (one X) p.d p.a m
      (a.weighted_mean μ g) (expectation_one a.law)
  rw [Real.norm_eq_abs] at hl
  have hs := mul_le_mul_of_nonneg_left hl hd
  rw [show (p.d:ℝ)*|expectation a.law q| = |(p.d:ℝ)*expectation a.law q| by rw [abs_mul,abs_of_nonneg hd], ht] at hs
  change |(p.d:ℝ)*m| ≤ _ at hm
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp hm).1,(abs_le.mp hm).2]

def control (hn : GammaRatio.shape 𝕜 = p.a) : Control p (feature b) (col b) where
  measurable i := (col_cont b i).measurable
  estimate := estimate b hn

theorem exact_anchor (hn : GammaRatio.shape 𝕜 = p.a) (a : G) :
    (tests (control b hn) (columns b)).gamma = (tests (control b hn) (columns b)).gammaSigned ∧
    (tests (control b hn) (columns b)).gamma =
      (p.d:ℝ)*(slice (control b hn) (columns b)).cIso p.d a - 1 ∧
    (tests (control b hn) (columns b)).gamma ≤ (p.d:ℝ)*(2*p.L)+1 :=
  controlled (control b hn) (columns b) a

theorem parseval_linear (hn : GammaRatio.shape 𝕜 = p.a)
    {ι : Type*} {w : ι → E} (hw : Simplex.IsParseval 𝕜 w) (g : F X) :
    |∑' i, ‖w i‖^2 * value g (Families.ray b (w i))| ≤
      (if p.n = 2 then 3*(p.d:ℝ)+13 else 4*(p.d:ℝ)+9) * ‖S b g‖ := by
  haveI := Families.probability b hw
  rw [(Families.evaluation b (integrable_value g (Measure.sum (Families.atoms b w)))).tsum_eq]
  refine (estimate b hn (Families.isotropic_of_frame b hw) g).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  split
  · exact (p.bounds.2.2.1 ‹_›).2
  · exact (p.bounds.2.2.2 (by have := p.valid; omega)).2

end ProjectiveMomentLifting.Concrete
