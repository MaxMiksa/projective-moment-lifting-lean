import ProjectiveMomentLifting.RealAnchorProjection

/-! The real three-dimensional bound for arbitrary Parseval families. -/
noncomputable section
namespace ProjectiveMomentLifting.RealAnchor
open MeasureTheory Borel Measured Realized Kernels Coordinates
open scoped Haar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "X" => Coordinates.Unit E

set_option maxHeartbeats 1500000

/-- Indexing data for the three columns only. The marginal law below is real. -/
def columnsPlan : Grouped.Plan := ⟨3,1,Or.inr ⟨rfl,le_rfl⟩⟩

variable (b : OrthonormalBasis (Fin columnsPlan.d) ℝ E)

theorem reduction {f : E → ℝ} (hf : @Measurable E ℝ (borel E) _ f)
    (hp : Haar.Phase f ℝ) {C B : ℝ} (hb : ∀ y, |f y| ≤ C)
    (hr : Positive.Frames ℝ (Fin (Module.finrank ℝ E)) f 0 B)
    (g : F X) (hg : ∀ x, value g x = f (vec x)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      |3*(∫ y, value g y ∂μ)| ≤ B ∧
      ∀ x, |value g x - 3*((3*(1/2)+1)*
        (∫ y, overlap (feature b) x y * value g y ∂μ) -
        (1/2)*(∫ y, value g y ∂μ))| ≤ 4*B := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hd : Module.finrank ℝ E = 3 := (Concrete.dimension b).symm
  obtain ⟨a,ha,hl⟩ := Dirichlet.axis (by omega : 2 ≤ Module.finrank ℝ E) Dirichlet.real_shape
  rw [hd] at hl
  push_cast at hl
  let μ := Haar.sphere ℝ a
  have hs : ∀ᵐ y ∂μ, ‖y‖ = 1 := Haar.support ha
  have hm := (OrbitLaw.haar_basis ha hf hb).bound hr
  rw [sub_zero,hd] at hm
  push_cast at hm
  have ht := Concrete.restrict_measurable b
  have eq : (∫ y, value g y ∂μ.map (Concrete.restrictUnit b)) = ∫ y, f y ∂μ := by
    rw [integral_map ht.aemeasurable (measurable_value g).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    rw [hg,Concrete.on_unit b y hy]
    rfl
  refine ⟨μ.map (Concrete.restrictUnit b),isProbabilityMeasure_map ht.aemeasurable,?_,fun x => ?_⟩
  · rw [eq]
    exact hm
  · have hi : Measurable (fun y => overlap (feature b) x y * value g y) :=
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul
        (measurable_value (feature b i)))).mul (measurable_value _)
    have e : (∫ y, overlap (feature b) x (Concrete.restrictUnit b y) *
        value g (Concrete.restrictUnit b y) ∂μ) =
        ∫ y, Haar.height ℝ (vec x) y * f y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      rw [overlap_eq,hg,Concrete.on_unit b y hy]
      rfl
    rw [integral_map ht.aemeasurable hi.aestronglyMeasurable,e,eq,hg]
    exact projection hd ha (norm_vec _) hl hp hf hb hr

theorem estimate (a : Iso columnsPlan.d (feature b)) (g : F X) {B : ℝ}
    (hB : 0 ≤ B) (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : |3*(∫ y, value g y ∂μ)| ≤ B)
    (h : ∀ x, |value g x - 3*((3*(1/2)+1)*
        (∫ y, overlap (feature b) x y * value g y ∂μ) -
        (1/2)*(∫ y, value g y ∂μ))| ≤ 4*B) :
    |3 * expectation a.law g| ≤ 13 * B := by
  let m := ∫ y, value g y ∂μ
  let u := weighted μ (feature b) g
  let q := g - (3:ℝ) • (((3*(1/2)+1):ℝ) • u - ((1/2)*m) • one X)
  have hq : ‖q‖ ≤ 4*B := by
    apply uniform_bound _ (by positivity)
    intro x
    change ‖value g x - 3*((3*(1/2)+1)*value u x - (1/2)*m*1)‖ ≤ _
    rw [Real.norm_eq_abs,mul_one,weighted_eval]
    exact h x
  have he : ‖expectation a.law q‖ ≤ ‖q‖ := by
    have t := norm_integral_le_of_norm_le_const (μ := a.law) (f := value q)
      (C := ‖q‖) (Filter.Eventually.of_forall fun y => value_bound q y)
    simpa [Measure.real] using t
  have hl := he.trans hq
  have hu : 3 * expectation a.law u = m := by
    have e := a.weighted_mean μ g
    rw [show (columnsPlan.d:ℝ) = 3 by norm_num [columnsPlan]] at e
    exact e
  have ht : 3*expectation a.law q = 3*expectation a.law g - 3*m :=
    Concrete.integrate_projection (Z := F X) (expectation a.law) g u (one X) 3 (1/2) m
      hu (expectation_one a.law)
  change |3*m| ≤ B at hm
  rw [Real.norm_eq_abs,abs_le] at hl
  rw [abs_le] at hm ⊢
  constructor <;> linarith

include b in
theorem bound : GammaBounds.Bound ℝ E 3 13 := by
  intro f hm hs hb B hB hr ι w hw
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨M,hM⟩ := hb
  let g := pack (f ∘ vec) ((show Measurable f from hm).comp vec_cont.measurable) M (fun x => hM _)
  have hp : Haar.Phase f ℝ := fun z hz y =>
    hs y z (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))
  have hd : Module.finrank ℝ E = 3 := (Concrete.dimension b).symm
  have hf : Positive.Frames ℝ (Fin (Module.finrank ℝ E)) f 0 B := by
    rw [hd]
    intro u hu
    have hu' := hu.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin,hd])
    rw [sub_zero]
    simpa only [OrthonormalBasis.coe_mk] using hr (OrthonormalBasis.mk hu hu'.ge)
  obtain ⟨μ,hμ,hm',h⟩ := reduction b hm hp hM hf g (fun _ => rfl)
  have hv (i) : ‖w i‖^2 * f (w i) = ‖w i‖^2 * value g (Families.ray b (w i)) := by
    by_cases hi : w i = 0
    · simp [hi]
    change _ = _ * f (vec (Families.ray b (w i)))
    rw [Families.ray,dif_neg hi]
    exact congrArg (‖w i‖^2 * ·) (hs _ _ (inv_ne_zero (by simp [hi]))).symm
  haveI := Families.probability b hw
  simp_rw [hv]
  rw [(Families.evaluation b (integrable_value g (Measure.sum (Families.atoms b w)))).tsum_eq]
  have e := estimate b (Families.isotropic_of_frame b hw) g hB μ hm' h
  rw [show (columnsPlan.d:ℝ) = 3 by norm_num [columnsPlan]]
  exact e

theorem finite : Extrema.gamma ℝ 3 ≤ ((13:ℝ) : EReal) :=
  GammaBounds.fix_target (by decide) (bound (Simplex.basis ℝ 3))

end ProjectiveMomentLifting.RealAnchor
