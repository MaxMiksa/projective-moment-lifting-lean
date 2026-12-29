import ProjectiveMomentLifting.HigherLiftEstimate
import ProjectiveMomentLifting.Simultaneous

/-! From the isotropic estimate to all Parseval families, with zero columns allowed. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open Coordinates Measured
def grouped (p : Plan) : Grouped.Plan :=
  ⟨p.d,p.n,by
    have hd : 4 ≤ p.d := by nlinarith [p.threshold,p.order]
    have := p.field
    omega⟩

variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

theorem isotropic (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ)) (h : Correlation 𝕜 E p)
    (σ : Iso p.d (feature (p := grouped p) b))
    (hf : Measurable f) (hp : Phase f 𝕜) (hc : ∀ y, |f y| ≤ C)
    (hB : 0 ≤ B) (hr : ∀ u : OrthonormalBasis (Fin p.d) 𝕜 E, |∑ i, f (u i)| ≤ B) :
    |(p.d:ℝ)*(∫ x, f (vec x) ∂σ.law)| ≤ upper p * B := by
  let μ := σ.law.map vec
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_map vec_cont.measurable.aemeasurable
  have hs : ∀ᵐ x ∂μ, ‖x‖ = 1 :=
    (ae_map_iff vec_cont.measurable.aemeasurable
      (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
      (Filter.Eventually.of_forall norm_vec)
  have hi (y : E) (hy : ‖y‖ = 1) : (p.d:ℝ)*(∫ x, height 𝕜 x y ∂μ) = 1 := by
    have hm : Continuous (fun x => height 𝕜 x y) := (continuous_id.inner continuous_const).norm.pow 2
    rw [integral_map vec_cont.measurable.aemeasurable hm.measurable.aestronglyMeasurable]
    have he := σ.moment ⟨y,hy⟩
    simp_rw [overlap_eq] at he
    exact he
  obtain ⟨c⟩ := ProjectiveModel.exists_chart (p := grouped p) b
  have hh := h c.a c.w c.ha c.hw c.ho μ inferInstance hs hi f hf hp ⟨C,hc⟩ B hB hr
  rw [← integral_map vec_cont.measurable.aemeasurable hf.aestronglyMeasurable]
  exact estimate p b hn c.ha c.hw c.ho hs hi hf hp hc hB hr hh

omit [MeasurableSpace E] [BorelSpace E] in
def PlaneBound (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] (p : Plan) :=
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  Correlation 𝕜 E p

omit [MeasurableSpace E] [BorelSpace E] in
include b in
theorem bound (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ)) (h : PlaneBound 𝕜 E p) :
    GammaBounds.Bound 𝕜 E p.d (upper p) := by
  intro f hm hs hb B hB hr ι w hw
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨M,hM⟩ := hb
  have hp : Phase f 𝕜 := fun z hz x => hs x z (norm_ne_zero_iff.mp (by rw [hz];norm_num))
  let q := grouped p
  have hv (i) : ‖w i‖^2*f (w i) = ‖w i‖^2*f (vec (Families.ray (p := q) b (w i))) := by
    by_cases hi : w i = 0
    · simp [hi]
    rw [Families.ray,dif_neg hi]
    exact congrArg (‖w i‖^2 * ·) (hs _ _ (inv_ne_zero (by simp [hi]))).symm
  haveI := Families.probability (p := q) b hw
  have hi : Integrable (fun x => f (vec x)) (Measure.sum (Families.atoms (p := q) b w)) :=
    bounded_integral ((show Measurable f from hm).comp vec_cont.measurable) (fun _ => hM _)
  simp_rw [hv]
  rw [(Families.evaluation (p := q) b hi).tsum_eq]
  exact isotropic p b hn h (Families.isotropic_of_frame (p := q) b hw) hm hp hM hB hr

open Filter Asymptotics Simplex
open scoped Topology

def PlaneEstimates (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :=
  ∀ p : Plan, p.n = n → PlaneBound 𝕜 (plane 𝕜 p.d) p

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem growth {n : ℕ} (hn : GammaRatio.shape 𝕜 = 1/(n:ℝ)) (h : PlaneEstimates 𝕜 n) :
    Growth.Estimate 𝕜 n := by
  intro p he
  exact bound p (Simplex.basis 𝕜 p.d) (by rw [he];exact hn) (h p he)

theorem real_asymptotic (h : PlaneEstimates ℝ 2) :
    (fun d => Growth.coefficient ℝ d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ)/Real.log d) ∧
    Tendsto (fun d => Growth.coefficient ℝ d / (d:ℝ)) atTop (𝓝 2) :=
  Growth.asymptotic ℝ (Or.inr rfl) Dirichlet.real_shape (growth Dirichlet.real_shape h)

theorem complex_asymptotic (h : PlaneEstimates ℂ 1) :
    (fun d => Growth.coefficient ℂ d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ)/Real.log d) ∧
    Tendsto (fun d => Growth.coefficient ℂ d / (d:ℝ)) atTop (𝓝 2) :=
  Growth.asymptotic ℂ (Or.inl rfl) Dirichlet.complex_shape (growth Dirichlet.complex_shape h)

end ProjectiveMomentLifting.HigherLift
