import ProjectiveMomentLifting.Selection
import ProjectiveMomentLifting.Beta

noncomputable section
namespace ProjectiveMomentLifting.Kernels
open MeasureTheory ProbabilityTheory Grouped Borel

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

def pull {e : Y → X} (he : Measurable e) : F X →ₗ[ℝ] F Y where
  toFun f := pack (value f ∘ e) ((measurable_value f).comp he) ‖f‖
    (fun y => value_bound f (e y))
  map_add' := fun _ _ => Borel.ext fun _ => rfl
  map_smul' := fun _ _ => Borel.ext fun _ => rfl

def sumMap {d : ℕ} (e : Fin d → Y → X) (he : ∀ i, Measurable (e i)) :
    F X →ₗ[ℝ] F Y := ∑ i, pull (he i)

theorem sumMap_eval {d : ℕ} (e : Fin d → Y → X) (he : ∀ i, Measurable (e i)) (f : F X) (y : Y) :
    value (sumMap e he f) y = ∑ i, value f (e i y) := by
  change (tests Y).eval y _ = _
  rw [sumMap, LinearMap.sum_apply, map_sum]
  rfl

/-- Coordinates can be taken in any real orthonormal basis of
the self-adjoint matrices for the trace inner product. -/
def momentSpace (v : I → F X) : Submodule ℝ (F X) :=
  Submodule.span ℝ (insert (one X) (Set.range v))

def overlap (v : I → F X) (x y : X) := ∑ i, value (v i) x * value (v i) y

def weighted (μ : Measure X) (v : I → F X) (f : F X) : F X :=
  ∑ i, (∫ y, value (v i) y * value f y ∂μ) • v i

theorem weighted_eval (μ : Measure X) [IsFiniteMeasure μ] (v : I → F X) (f : F X) (x : X) :
    value (weighted μ v f) x = ∫ y, overlap v x y * value f y ∂μ := by
  have hi (i : I) : Integrable (fun y => value (v i) y * value f y) μ :=
    (integrable_const (‖v i‖*‖f‖)).mono'
      ((measurable_value _).mul (measurable_value _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul (value_bound _ _) (value_bound _ _) (norm_nonneg _) (norm_nonneg _))
  change (tests X).eval x _ = _
  rw [weighted, map_sum]
  simp_rw [overlap, Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum _ (fun i _ => (hi i).const_mul (value (v i) x))]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, integral_const_mul, mul_comm]
  rfl

theorem weighted_mem (μ : Measure X) (v : I → F X) (f : F X) : weighted μ v f ∈ momentSpace v := by
  exact (momentSpace v).sum_mem (fun i _ => (momentSpace v).smul_mem _
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))))

variable {p : Plan} {v : I → F X} {e : Fin p.d → Y → X}

/-- The same three Markov kernels must work simultaneously on *all*
bounded Borel tests. The large and singleton groups are specified
before size biasing. -/
structure Orbit (p : Plan) (v : I → F X) (e : Fin p.d → Y → X) where
  measurable : ∀ i, Measurable (e i)
  μ : Measure X
  prob : IsProbabilityMeasure μ
  A : Kernel X Y
  B : Kernel X Y
  H : Kernel X Y
  axial : IsMarkovKernel A
  mixture : IsMarkovKernel B
  invariant : IsMarkovKernel H
  independent : ∀ g : F Y, ∃ c : ℝ, ∀ x, (∫ y, value g y ∂H x) = c
  haar : ∀ f : F X, ∀ x, (∫ y, ∑ i, value f (e i y) ∂H x) = p.d * ∫ y, value f y ∂μ
  orbit : ∀ (f : F X) (x : X), ∃ h : ℝ → ℝ, Measurable h ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 1, |h t| ≤ ‖f‖) ∧
    (∫ t, h t ∂Beta.base p.d p.a) = (∫ y, value f y ∂μ) ∧
    (∫ t, t * h t ∂Beta.base p.d p.a) = (∫ y, overlap v x y * value f y ∂μ) ∧
    (∫ y, ∑ i, value f (e i y) ∂A x) = value f x + ((p.d:ℝ)-1)*h 0 ∧
    (∫ y, ∑ i, value f (e i y) ∂B x) = (p.z:ℝ)*h 0 +
      ((p.j:ℝ)*(∫ t, h t ∂Beta.law (p.a+1) (((p.d:ℝ)-1)*p.a)) +
       (p.r:ℝ)*(∫ t, h t ∂Beta.law p.a (((p.d:ℝ)-1)*p.a+1)))

theorem tilted (p : Plan) {h : ℝ → ℝ} (hm : Measurable h) (C : ℝ)
    (hC : ∀ t ∈ Set.Ioo (0:ℝ) 1, |h t| ≤ C) :
    (p.j:ℝ)*(∫ t, h t ∂Beta.law (p.a+1) (((p.d:ℝ)-1)*p.a)) +
       (p.r:ℝ)*(∫ t, h t ∂Beta.law p.a (((p.d:ℝ)-1)*p.a+1)) =
    (p.d:ℝ)*(p.j*(∫ t, t*h t ∂Beta.base p.d p.a) + (p.r/((p.d:ℝ)-1))*
      ((∫ t, h t ∂Beta.base p.d p.a)-(∫ t, t*h t ∂Beta.base p.d p.a))) := by
  have hd : (1:ℝ) < p.d := by linarith [p.dimension]
  have ha : 0 < p.a := by
    have hn : 0 < p.n := by have := p.valid; omega
    unfold Plan.a
    positivity
  have hf : Integrable h (Beta.base p.d p.a) :=
    Beta.bounded_integrable ha (mul_pos (sub_pos.mpr hd) ha) hm hC
  have ht : Integrable (fun t => t*h t) (Beta.base p.d p.a) := by
    apply Beta.bounded_integrable ha (mul_pos (sub_pos.mpr hd) ha) (measurable_id.mul hm) (C := C)
    intro t hx
    rw [id_eq, abs_mul, abs_of_pos hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2.le).trans (hC t hx)
  have hs : Integrable (fun t => h t - t*h t) (Beta.base p.d p.a) := hf.sub ht
  rw [Beta.grouped_marginal hd ha _ _ hm hC, ← integral_sub hf ht,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (ht.const_mul _) (hs.const_mul _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

namespace Orbit
variable (o : Orbit p v e)
attribute [local instance] Orbit.axial Orbit.mixture Orbit.invariant Orbit.prob

def equator (f : F X) : F X :=
  ((p.d:ℝ)-1)⁻¹ • (operator o.A (sumMap e o.measurable f) - f)

theorem equator_eval (f : F X) (x : X) (t : ℝ)
    (h : (∫ y, ∑ i, value f (e i y) ∂o.A x) = value f x + ((p.d:ℝ)-1)*t) :
    value (o.equator f) x = t := by
  change ((p.d:ℝ)-1)⁻¹ * (value (operator o.A _) x - value f x) = t
  simp_rw [operator_apply, sumMap_eval, h, add_sub_cancel_left]
  exact inv_mul_cancel_left₀ (by linarith [p.dimension]) _

def marginals : Marginals p (momentSpace v) (one Y) (one X) (sumMap e o.measurable) where
  A := law o.A
  B := law o.B
  H := law o.H
  equatorial := o.equator
  mean f := (∫ y, value f y ∂o.μ) • one X
  weighted := weighted o.μ v
  fixed f := by
    apply Borel.ext
    intro x
    obtain ⟨h,_,_,_,_,ha,_⟩ := o.orbit f x
    change value (operator o.A _) x = value f x + ((p.d:ℝ)-1)*value (o.equator f) x
    simp_rw [operator_apply, sumMap_eval, o.equator_eval f x _ ha, ha]
  haar f := by
    apply Borel.ext
    intro x
    change value (operator o.H _) x = (p.d:ℝ) * ((∫ y, value f y ∂o.μ) * 1)
    simp_rw [operator_apply, sumMap_eval, o.haar, mul_one]
  grouped f := by
    apply Borel.ext
    intro x
    obtain ⟨h,hm,hC,h₀,h₁,ha,hb⟩ := o.orbit f x
    change value (operator o.B _) x = (p.z:ℝ)*value (o.equator f) x +
      (p.d:ℝ)*(p.j*value (weighted o.μ v f) x + (p.r/((p.d:ℝ)-1))*
        ((∫ y, value f y ∂o.μ)*1-value (weighted o.μ v f) x))
    simp_rw [operator_apply, sumMap_eval, hb, tilted p hm _ hC, h₀, h₁, o.equator_eval f x _ ha,
      weighted_eval, mul_one]
  common g := by
    obtain ⟨c,hc⟩ := o.independent g
    have he : (law o.H).op g = c • one X := by
      apply Borel.ext
      intro x
      exact (hc x).trans (mul_one c).symm
    rw [he]
    exact (momentSpace v).smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  constants f := (momentSpace v).smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  second := weighted_mem o.μ v

theorem right_inverse :
    Selection.selection (momentSpace v) (sumMap e o.measurable) (1+p.L) ∧
    Selection.selection (momentSpace v) (sumMap e o.measurable) 4 :=
  Selection.grouped o.marginals (law_kernel o.A) (law_kernel o.B)

end Orbit
end ProjectiveMomentLifting.Kernels
