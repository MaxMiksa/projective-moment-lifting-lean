import ProjectiveMomentLifting.DiscountEstimate
import ProjectiveMomentLifting.LowLists

noncomputable section
namespace ProjectiveMomentLifting.Discount
open MeasureTheory Real OrbitLaw Quotient Finite

set_option maxHeartbeats 800000

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {a : Space}

theorem square_sum {z : Space} (hz : ‖z‖ = 1) :
    ∑ i, (z i)^2 = 1 := by
  have h := real_inner_self_eq_norm_sq z
  simpa [PiLp.inner_apply, RCLike.inner_apply, hz, sq] using h

theorem coord_cont (i : Fin 3) : Continuous (fun z : Space => z i) :=
  (EuclideanSpace.proj i).continuous

theorem continuous_integrable (ha : ‖a‖ = 1) {g : Space → ℝ} (hg : Continuous g) :
    Integrable g (Haar.sphere ℝ a) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn hg.continuousOn
  apply (integrable_const C).mono' hg.aestronglyMeasurable
  filter_upwards [Haar.support (𝕜 := ℝ) ha] with z hz
  exact hC z (by simpa [Metric.mem_sphere] using hz)

def total (h : ℝ → ℝ) (z : Space) := ∑ i, h ((z i)^2)

theorem coordinate_mean (ha : ‖a‖ = 1) {h : ℝ → ℝ} (hm : Measurable h)
    (i : Fin 3) :
    (∫ z, h ((z i)^2) ∂Haar.sphere ℝ a) = ∫ t, h t ∂Beta.base (3:ℕ) (1/(2:ℕ)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have m := Dirichlet.sphere_marginal e ha (by decide) i
  rw [Fintype.card_fin, Dirichlet.real_shape] at m
  rw [← m, integral_map (Haar.height_cont _).measurable.aemeasurable hm.aestronglyMeasurable]
  simp [Haar.height, e, Real.norm_eq_abs]

theorem total_mean (ha : ‖a‖ = 1) {h : ℝ → ℝ} (hm : Measurable h)
    {C : ℝ} (hb : ∀ t, |h t| ≤ C) :
    Integrable (total h) (Haar.sphere ℝ a) ∧
      (∫ z, total h z ∂Haar.sphere ℝ a) = 3 * ∫ t, h t ∂Beta.base (3:ℕ) (1/(2:ℕ)) := by
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) :
      Integrable (fun z : Space => h ((z i)^2)) (Haar.sphere ℝ a) :=
    bounded_integral (hm.comp ((coord_cont i).pow 2).measurable) (fun z => hb _)
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  unfold total
  rw [integral_finset_sum _ hi]
  simp [coordinate_mean ha hm]

theorem tail_bound (ha : ‖a‖ = 1) {Y : Space → ℝ} (hy : Continuous Y)
    (hv : (∫ z, (Y z - 1)^2 ∂Haar.sphere ℝ a) = π^2/20 + π/5 - 1)
    (hc : ∀ {h : ℝ → ℝ}, Measurable h → ∀ {C : ℝ}, (∀ t, |h t| ≤ C) →
      (∫ z, Y z * total h z ∂Haar.sphere ℝ a) = ∫ q, ∑ i, h (q i) ∂LowLists.tail.μ)
    {f : Vec ℝ 3 → ℝ} (o : FullOrbit f 2) {x : Vec ℝ 3} (hx : UnitVec x)
    {b r : ℝ} (hr : ∀ U, Quotient.Basis U → |(∑ i, f (U i))-b| ≤ r) :
    |(∫ q, ∑ i, o.h x (q i) ∂LowLists.tail.μ) - 3*o.m| ≤
      √(π^2/20 + π/5 - 1) * r := by
  have hm : (∫ z, Y z ∂Haar.sphere ℝ a) = 1 := by
    have h := hc (h := fun _ => 1) measurable_const (C := 1) (by simp)
    norm_num [total, integral_mul_const, Measure.real] at h
    linarith
  obtain ⟨C,hC⟩ := o.bounded_all
  have hF : ∀ᵐ z ∂Haar.sphere ℝ a, |total (o.h x) z - b| ≤ r := by
    filter_upwards [Haar.support (𝕜 := ℝ) ha] with z hz
    exact (o.deterministic hx (fun i => (z i)^2) (fun _ => sq_nonneg _) (square_sum hz)).bound hr
  obtain ⟨hi,he⟩ := total_mean ha (o.measurable x hx) (hC x)
  have t := fluctuation (continuous_integrable ha hy) hm
    (continuous_integrable ha ((hy.sub continuous_const).pow 2)) hi hF
  rw [hv, hc (o.measurable x hx) (hC x), he, o.mean x hx] at t
  exact t

/-- The scalar correction to the quadratic form is independent of the test ray. -/
theorem fit_of_weight (ha : ‖a‖ = 1) {Y : Space → ℝ} (hy : Continuous Y)
    (hv : (∫ z, (Y z - 1)^2 ∂Haar.sphere ℝ a) = π^2/20 + π/5 - 1)
    (hc : ∀ {h : ℝ → ℝ}, Measurable h → ∀ {C : ℝ}, (∀ t, |h t| ≤ C) →
      (∫ z, Y z * total h z ∂Haar.sphere ℝ a) = ∫ q, ∑ i, h (q i) ∂LowLists.tail.μ)
    (f : Vec ℝ 3 → ℝ) (hf : BorelRay f) (r : ℝ) (hr : r ∈ Radii f) :
    u * r ∈ Errors f := by
  obtain ⟨o⟩ := finite_orbit (by decide) Dirichlet.real_shape f hf
  obtain ⟨b,hb⟩ := hr
  refine ⟨affine o.A (15/2) (3/2*o.m - b), hermitian_affine o.matrix _ _, ?_⟩
  intro x hx
  rw [eval_affine _ _ _ hx]
  obtain ⟨C,hC⟩ := o.bounded_all
  have diff := LowLists.difference (o.measurable x hx) (hC x)
  have mt := o.moment x hx
  have mn := o.mean x hx
  push_cast at mt mn
  rw [mt, mn] at diff
  have axis := abs_le.mp ((o.axis x hx).bound hb)
  have pair := abs_le.mp ((o.simplex_integral hx LowLists.pair.μ id measurable_id
    LowLists.pair.support).bound hb)
  have tail := abs_le.mp (tail_bound ha hy hv hc o hx hb)
  norm_num at axis
  simp only [id_eq] at pair
  rw [abs_le, u]
  constructor <;> linarith

end ProjectiveMomentLifting.Discount
