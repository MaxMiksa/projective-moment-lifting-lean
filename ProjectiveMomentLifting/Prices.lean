import ProjectiveMomentLifting.SignedExtension
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Countably additive transport on a compact space of frames. The
cost uses the sum of the masses of the positive and negative parts.
An optimal pair is obtained directly, not just a net of lifts. -/
noncomputable section
namespace ProjectiveMomentLifting.Prices
open MeasureTheory BoundedContinuousFunction

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
  (e : ι → Y → X) (σ τ : Measure X)

def marginal (μ : Measure Y) : Measure X := ∑ i, μ.map (e i)

def values (f : X → ℝ) (y : Y) : ℝ := ∑ i, f (e i y)

def Lifts (B : ℝ) : Prop :=
  ∃ μ ν : Measure Y, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    μ.real Set.univ + ν.real Set.univ ≤ B ∧ marginal e μ + τ = marginal e ν + σ

def cost := sInf {B | Lifts e σ τ B}

theorem nonneg {B : ℝ} (h : Lifts e σ τ B) : 0 ≤ B := by
  obtain ⟨μ,ν,_,_,he,_⟩ := h
  exact le_trans (by positivity) he

theorem cost_le {B : ℝ} (h : Lifts e σ τ B) : cost e σ τ ≤ B :=
  csInf_le ⟨0,fun _ hh => nonneg e σ τ hh⟩ h

instance finite (μ : Measure Y) [IsFiniteMeasure μ] : IsFiniteMeasure (marginal e μ) := by
  unfold marginal
  infer_instance

theorem integrable {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hm : ∀ x, |f x| ≤ M)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hm x))

theorem integrate (he : ∀ i, Measurable (e i)) {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hm : ∀ x, |f x| ≤ M) (μ : Measure Y) [IsFiniteMeasure μ] :
    (∫ x, f x ∂marginal e μ) = ∫ y, values e f y ∂μ := by
  unfold marginal values
  rw [integral_finset_sum_measure (fun i _ => integrable hf hm _),
    integral_finset_sum _ (fun i _ => integrable (show Measurable (fun y => f (e i y)) from hf.comp (he i)) (fun _ => hm _) _)]
  exact Finset.sum_congr rfl fun i _ =>
    integral_map (he i).aemeasurable hf.aestronglyMeasurable

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

theorem bound (he : ∀ i, Measurable (e i)) {B : ℝ} (hl : Lifts e σ τ B)
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hm : ∀ x, |f x| ≤ M)
    {R : ℝ} (hr : 0 ≤ R) (ht : ∀ y, |values e f y| ≤ R) :
    |(∫ x, f x ∂σ) - (∫ x, f x ∂τ)| ≤ B*R := by
  obtain ⟨μ,ν,hμ,hν,hb,eq⟩ := hl
  have h := congrArg (fun a : Measure X => ∫ x, f x ∂a) eq
  dsimp only at h
  rw [integral_add_measure (integrable hf hm _) (integrable hf hm _),
    integral_add_measure (integrable hf hm _) (integrable hf hm _),
    integrate e he hf hm,integrate e he hf hm] at h
  have hi (a : Measure Y) [IsFiniteMeasure a] :
      |∫ y, values e f y ∂a| ≤ R * a.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y =>
      (Real.norm_eq_abs _).trans_le (ht y))
  rw [abs_le]
  constructor <;> nlinarith [(abs_le.mp (hi μ)).1,(abs_le.mp (hi μ)).2,
    (abs_le.mp (hi ν)).1,(abs_le.mp (hi ν)).2,mul_le_mul_of_nonneg_right hb hr]

variable [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  [TopologicalSpace Y] [T2Space Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
local notation "D" => (X →ᵇ ℝ)

def columnSum (he : ∀ i, Continuous (e i)) : D →ₗ[ℝ] C(Y,ℝ) where
  toFun f := ⟨values e f,continuous_finset_sum _ (fun i _ => f.continuous.comp (he i))⟩
  map_add' f g := by ext y; simp [values,Finset.sum_add_distrib]
  map_smul' a f := by ext y; simp [values,Finset.mul_sum]

omit [HasOuterApproxClosed X] in
theorem bi (f : D) (μ : Measure X) [IsFiniteMeasure μ] : Integrable (⇑f) μ :=
  integrable f.continuous.measurable (fun x => (Real.norm_eq_abs _).symm.trans_le
    (f.norm_coe_le_norm x)) μ

def functional : D →ₗ[ℝ] ℝ where
  toFun f := (∫ x, f x ∂σ) - ∫ x, f x ∂τ
  map_add' f g := by
    simp only [BoundedContinuousFunction.coe_add,Pi.add_apply,
      integral_add (bi f σ) (bi g σ),integral_add (bi f τ) (bi g τ)]
    ring
  map_smul' a f := by
    simp [integral_const_mul,mul_sub]

theorem existence (he : ∀ i, Continuous (e i)) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ f : D, |functional σ τ f| ≤ B * ‖columnSum e he f‖) :
    Lifts e σ τ B := by
  obtain ⟨μ,ν,hμ,hν,heq,hl⟩ := SignedExtension.signed (columnSum e he) (functional σ τ) hb h
  refine ⟨μ,ν,hμ,hν,heq.le,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  have hm (x : X) : |f x| ≤ ‖f‖ := (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)
  rw [integral_add_measure (bi f _) (bi f _), integral_add_measure (bi f _) (bi f _),
    integrate e (fun i => (he i).measurable) f.continuous.measurable hm,
    integrate e (fun i => (he i).measurable) f.continuous.measurable hm]
  have hh : (∫ y, values e f y ∂μ) - (∫ y, values e f y ∂ν) =
      (∫ x, f x ∂σ) - ∫ x, f x ∂τ := hl f
  linarith

theorem attained (he : ∀ i, Continuous (e i)) {B : ℝ} (h : Lifts e σ τ B) :
    Lifts e σ τ (cost e σ τ) := by
  have hi : Set.Nonempty {u | Lifts e σ τ u} := ⟨B,h⟩
  apply existence e σ τ he (le_csInf hi fun _ hu => nonneg e σ τ hu)
  intro f
  have hb (t : ℝ) (ht : Lifts e σ τ t) : |functional σ τ f| ≤ t * ‖columnSum e he f‖ :=
    bound e σ τ (fun i => (he i).measurable) ht f.continuous.measurable
      (fun x => (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x))
      (norm_nonneg _) (fun y => (Real.norm_eq_abs _).symm.trans_le
        ((columnSum e he f).norm_coe_le_norm y))
  by_cases hz : ‖columnSum e he f‖ = 0
  · simpa only [hz,mul_zero] using hb B h
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  exact (div_le_iff₀ hp).mp (le_csInf hi fun t ht => (div_le_iff₀ hp).mpr (hb t ht))

end ProjectiveMomentLifting.Prices
