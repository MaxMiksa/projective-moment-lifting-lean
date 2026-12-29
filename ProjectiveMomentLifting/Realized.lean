import Mathlib.LinearAlgebra.Basis.VectorSpace
import ProjectiveMomentLifting.Measured

noncomputable section
set_option synthInstance.maxHeartbeats 150000
namespace ProjectiveMomentLifting.Realized
open Borel Kernels MeasureTheory Grouped Parseval Measured

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] {v : I → F X} {p : Plan} {e : Fin p.d → Y → X}
section Markov
variable (o : Orbit p v e)

attribute [local instance] Orbit.axial Orbit.mixture Orbit.invariant Orbit.prob

theorem isotropic (x : X) (a : Iso p.d v) :
    Isotropic (F := F X) (G := F Y) p.d (sumMap e o.measurable) o.marginals.mean o.marginals.weighted
      (expectation a.law) (expectation (o.H x)) := by
  refine ⟨expectation_bound _, expectation_bound _, ?_, ?_⟩
  · intro f
    change (p.d:ℝ) * expectation a.law ((∫ z, value f z ∂o.μ) • one X) =
      ∫ b, value (sumMap e o.measurable f) b ∂o.H x
    rw [map_smul, expectation_one]
    simp_rw [sumMap_eval, o.haar, smul_eq_mul, mul_one]
  · intro f
    change (p.d:ℝ) * expectation a.law (weighted o.μ v f) =
      expectation a.law ((∫ z, value f z ∂o.μ) • one X)
    rw [a.weighted_mean, map_smul, expectation_one, smul_eq_mul, mul_one]

theorem probability_lift (x : X) (a : Iso p.d v) :
    ∃ L : F Y →L[ℝ] ℝ, Selection.tv (F Y) L ≤ 2*p.L + 1/p.d ∧
      ∀ f, L (sumMap e o.measurable f) = ∫ z, value f z ∂a.law := by
  have hd : (0:ℝ) < p.d := by linarith [p.dimension]
  exact ⟨_, o.marginals.split.probability_norm hd (by linarith [p.bounds.1])
    (expectation_bound a.law) (expectation_bound (o.H x)),
    o.marginals.split.restore hd (o.marginals.trace_identity (isotropic o x a))⟩


structure Control (p : Plan) (v : I → F X) (e : Fin p.d → Y → X) where
  measurable : ∀ i, Measurable (e i)
  estimate : ∀ (a : Iso p.d v) (f : F X), |(p.d:ℝ) * expectation a.law f| ≤
    ((p.d:ℝ)*(2*p.L)+1) * ‖sumMap e measurable f‖

def ofOrbit (x : X) : Control p v e where
  measurable := o.measurable
  estimate a f := o.marginals.split.frame_bound (by linarith [p.dimension]) (by linarith [p.bounds.1])
    (expectation_bound a.law) (expectation_bound (o.H x))
    (o.marginals.trace_identity (isotropic o x a)) f

end Markov

variable (o : Control p v e)
variable [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X]
  [MeasurableSingletonClass X] [CompactSpace Y] [Nonempty Y]

/-- The topological and algebraic requirements on the column maps.
No extremum, lifting or boundedness hypothesis on the slice is used. -/
structure Columns (p : Plan) (v : I → F X) (e : Fin p.d → Y → X) where
  axis : X
  cont : ∀ i, Continuous (e i)
  resolution : ∀ b y, ∑ i, overlap v (e i b) y = 1
  distinct : ∃ (f : F X) (a b : Y), Continuous (value f) ∧
    (∑ i, value f (e i a)) ≠ ∑ i, value f (e i b)
  rotate : ∀ a b : Y, ∃ (u : X ≃ₜ X) (w : Y ≃ Y), w a = b ∧
    (∀ x y, overlap v (u x) (u y) = overlap v x y) ∧
    ∀ i y, u (e i y) = e i (w y)

def smoothSpace (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Submodule ℝ (F X) where
  carrier := {f | Continuous (value f)}
  zero_mem' := continuous_const
  add_mem' := fun {_ _} hf hg => Continuous.add hf hg
  smul_mem' := fun c _ hf => (continuous_const (y := c)).mul hf

def S : smoothSpace X →ₗ[ℝ] F Y :=
  (sumMap e o.measurable).comp (smoothSpace X).subtype

def P : Submodule ℝ (F Y) := LinearMap.range (S o)

def center (p : Plan) : smoothSpace X := ⟨(1 / (p.d:ℝ)) • one X, by change Continuous (fun _ : X => (1/(p.d:ℝ))*1); exact continuous_const⟩

def groupOf {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Q : Submodule ℝ Z) :
    NormedAddCommGroup Q := inferInstance

local instance grp : NormedAddCommGroup (P o) := groupOf (Z := F Y) (P o)

def spaceOf {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Q : Submodule ℝ Z) :
    NormedSpace ℝ Q := inferInstance

local instance nsp : NormedSpace ℝ (P o) :=
  spaceOf (Z := F Y) (P o)

def unit : P o := (S o).rangeRestrict (center p)

theorem hd (p : Plan) : 0 < p.d := by have := p.valid; omega

omit [TopologicalSpace Y] [BorelSpace X] [MeasurableSingletonClass X] [CompactSpace Y] [Nonempty Y] in
theorem sum_eval (f : smoothSpace X) (b : Y) :
    value (S o f) b = ∑ i, value f.val (e i b) := sumMap_eval _ _ _ _

theorem unit_eval (b : Y) : value (unit o).val b = 1 := by
  change value (S o (center p)) b = 1
  rw [sum_eval]
  change (∑ _i : Fin p.d, (1/(p.d:ℝ))*1) = 1
  have h : (p.d:ℝ) ≠ 0 := by exact_mod_cast (hd p).ne'
  simp [h]

theorem unit_norm : ‖unit o‖ = 1 := by
  apply le_antisymm
  · apply uniform_bound (unit o).val zero_le_one
    simp [unit_eval]
  · have h := value_bound (unit o).val (Classical.arbitrary Y)
    rw [unit_eval, norm_one] at h
    exact h


local instance smoothGroup : NormedAddCommGroup (smoothSpace X) :=
  groupOf (Z := F X) (smoothSpace X)

local instance smoothModule : NormedSpace ℝ (smoothSpace X) :=
  spaceOf (Z := F X) (smoothSpace X)

theorem zero_norm {V : Type*} [NormedAddCommGroup V] : ‖(0:V)‖ = 0 := norm_zero
theorem section_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (l : V →ₗ[ℝ] W) : ∃ m : LinearMap.range l →ₗ[ℝ] V, l.rangeRestrict.comp m = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _ l.range_rangeRestrict

set_option maxHeartbeats 600000 in
theorem descend (a : Iso p.d v) :
    ∃ L : P o →L[ℝ] ℝ, ‖L‖ ≤ (p.d:ℝ)*(2*p.L)+1 ∧ ∀ f : smoothSpace X,
      L ((S o).rangeRestrict f) = (p.d:ℝ) * expectation a.law f.val := by
  let M := (p.d:ℝ)*(2*p.L)+1
  obtain ⟨l,hl⟩ := section_map (V := ↥(smoothSpace X)) (W := F Y) (S o)
  have hr (g : P o) : S o (l g) = g.val :=
    congrArg Subtype.val (LinearMap.congr_fun hl g)
  let m : smoothSpace X →ₗ[ℝ] ℝ :=
    (p.d:ℝ) • (expectation a.law).toLinearMap.comp (smoothSpace X).subtype
  have h (f : smoothSpace X) : |m f| ≤ M * ‖S o f‖ := o.estimate a f.val
  have h' (g : P o) : ‖(m.comp l) g‖ ≤ M * ‖g‖ := by
    rw [Real.norm_eq_abs]
    exact (h (l g)).trans_eq (by rw [hr]; rfl)
  refine ⟨_,(m.comp l).mkContinuous_norm_le (by
    have := zero_le_one.trans p.bounds.1; positivity) h',fun f => ?_⟩
  let g := (S o).rangeRestrict f
  have t := h (l g - f)
  rw [map_sub,map_sub,hr,show (g : F Y) = S o f from rfl,sub_self,zero_norm (V := F Y),mul_zero,
    abs_nonpos_iff, sub_eq_zero] at t
  exact t

def T (_x : X) (a : Iso p.d v) : P o →L[ℝ] ℝ := (descend o a).choose

theorem T_eval (x : X) (a : Iso p.d v) (f : smoothSpace X) :
    T o x a ((S o).rangeRestrict f) = (p.d:ℝ) * ∫ z, value f.val z ∂a.law :=
  (descend o a).choose_spec.2 f

theorem T_bound (x : X) (a : Iso p.d v) :
    Selection.tv (P o) (T o x a) ≤ (p.d:ℝ)*(2*p.L)+1 :=
  (descend o a).choose_spec.1

variable (c : Columns p v e)

def base (c : Columns p v e) (b : Y) : Iso p.d v := ofBasis (hd p) c.resolution b

theorem base_eval (b : Y) (g : P o) : T o c.axis (base c b) g = value g.val b := by
  obtain ⟨f,rfl⟩ := (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict (S o))) g
  rw [T_eval]
  exact (empirical_eval (hd p) (fun i => e i b) (measurable_value f.val)).trans
    (sum_eval o f b).symm

include c in
theorem ends (g : P o) : ∃ (b a : Y) (r : ℝ),
    value g.val b = r - ‖g - r • unit o‖ ∧ value g.val a = r + ‖g - r • unit o‖ := by
  have hc : Continuous (value g.val) := by
    obtain ⟨f,rfl⟩ := (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict (S o))) g
    change Continuous (value (S o f))
    rw [show value (S o f) = fun b => ∑ i, value f.val (e i b) by funext; exact sum_eval o _ _]
    exact continuous_finset_sum _ fun i _ => (show Continuous (value f.val) from f.property).comp (c.cont i)
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  let r := (value g.val a + value g.val b)/2
  have diff (y : Y) : value (g - r • unit o).val y = value g.val y - r := by
    change value g.val y - r * value (unit o).val y = _
    rw [unit_eval, mul_one]
  have up : ‖g - r • unit o‖ ≤ value g.val a - r := by
    apply uniform_bound (g - r • unit o).val
    · unfold r; linarith [show value g.val b ≤ value g.val a from ha (Set.mem_univ b)]
    intro y
    rw [diff,Real.norm_eq_abs,abs_le]
    unfold r
    constructor <;> linarith [show value g.val y ≤ value g.val a from ha (Set.mem_univ y),
      show value g.val b ≤ value g.val y from hb (Set.mem_univ y)]
  have lo := value_bound (g - r • unit o).val a
  rw [diff,Real.norm_eq_abs] at lo
  have eq := up.antisymm ((le_abs_self _).trans lo)
  refine ⟨b,a,r,?_⟩
  rw [eq]
  unfold r
  constructor <;> ring

def rotate (u : X ≃ₜ X) (f : smoothSpace X) : smoothSpace X :=
  ⟨pull u.symm.continuous.measurable f.val,
    (show Continuous (value f.val) from f.property).comp u.symm.continuous⟩

theorem move (a b : Y) : ∃ (U : P o → P o) (σ : Iso p.d v → Iso p.d v),
    (∀ g, ‖U g‖ = ‖g‖) ∧ σ (base c a) = base c b ∧
    ∀ i g, T o c.axis (σ i) (U g) = T o c.axis i g := by
  obtain ⟨u,w,hw,ho,he⟩ := c.rotate a b
  have onto := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict (S o))
  choose f hf using onto
  let U := fun g => (S o).rangeRestrict (rotate u (f g))
  have hU (g) (y) : value (U g).val (w y) = value g.val y := by
    change value (S o (rotate u (f g))) _ = _
    rw [sum_eval]
    have eq := sum_eval o (f g) y
    change value ((S o).rangeRestrict (f g)).val y = _ at eq
    rw [hf] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro i _
    change value (f g).val (u.symm (e i (w y))) = _
    rw [← he,u.symm_apply_apply]
  refine ⟨U, fun i => i.push u.toEquiv u.continuous.measurable ho, ?_, ?_, ?_⟩
  · intro g
    apply le_antisymm
    · apply uniform_bound (U g).val (norm_nonneg _)
      intro y
      obtain ⟨z,rfl⟩ := w.surjective y
      rw [hU]
      exact value_bound g.val z
    · apply uniform_bound g.val (norm_nonneg _)
      intro y
      rw [← hU g y]
      exact value_bound (U g).val (w y)
  · apply push_basis
    intro i
    exact (he i a).trans (by rw [hw])
  · intro i g
    have eq := T_eval o c.axis i (f g)
    rw [hf] at eq
    rw [eq]
    unfold U
    rw [T_eval]
    change (p.d:ℝ) * (∫ z, value (rotate u (f g)).val z ∂i.law.map u) = _
    rw [integral_map u.continuous.measurable.aemeasurable
      (measurable_value _).aestronglyMeasurable]
    simp only [show ∀ z, value (rotate u (f g)).val (u z) = value (f g).val z from fun z =>
      congrArg (value (f g).val) (u.symm_apply_apply z)]

def slice (c : Columns p v e) : Slice (Y := F Y) (P o) Y (Iso p.d v) where
  one := unit o
  unit := unit_norm o
  T := T o c.axis
  mass a := by
    rw [unit, T_eval]
    change (p.d:ℝ) * (∫ _ : X, (1/(p.d:ℝ))*1 ∂a.law) = 1
    have h : (p.d:ℝ) ≠ 0 := by exact_mod_cast (hd p).ne'
    simp [h]
  bounded := ⟨_, T_bound o c.axis⟩
  basis := base c
  contract b := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro g
    rw [base_eval,one_mul]
    exact value_bound _ _
  ends g := by
    simp_rw [base_eval]
    exact ends o c g
  varies := by
    obtain ⟨f,a,b,hf,h⟩ := c.distinct
    refine ⟨(S o).rangeRestrict ⟨f,hf⟩, a,b, ?_⟩
    rw [base_eval,base_eval]
    change value (S o ⟨f,hf⟩) a ≠ value (S o ⟨f,hf⟩) b
    rw [sum_eval,sum_eval]
    exact h
  move := move o c

def forget (X : Type*) [MeasurableSpace X] [TopologicalSpace X] :
    smoothSpace X →ₗ[ℝ] (X → ℝ) where
  toFun f := value f.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def model (X : Type*) [MeasurableSpace X] [TopologicalSpace X] :=
  LinearEquiv.ofInjective (forget X)
    (show Function.Injective (forget X) from fun _ _ h =>
      Subtype.ext (Borel.ext fun x => congrFun h x))

def tests (c : Columns p v e) : Slice.Tests (slice o c) (LinearMap.range (forget X)) p.d where
  pos := by linarith [p.dimension]
  sum := (S o).rangeRestrict.comp (model X).symm.toLinearMap
  onto := (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict (S o))).comp (model X).symm.surjective
  base := model X (center p)
  base_val _ := mul_one _
  base_sum := by
    change (S o).rangeRestrict ((model X).symm (model X (center p))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  lower g := by
    obtain ⟨f,rfl⟩ := (model X).surjective g
    refine ⟨‖f.val‖ + 1, by positivity, fun z => ?_⟩
    have h := value_bound f.val z
    rw [Real.norm_eq_abs] at h
    change _ ≤ value f.val z
    linarith [(abs_le.mp h).1]


theorem bound_peak {Z B M : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : Submodule ℝ Z} [Nontrivial R] [Nonempty M] (s : Slice R B M)
    (A : ℝ) (h : ∀ i, ‖s.T i‖ ≤ A) : peak s.T ≤ A := by
  apply (peak_spec s.T s.bounded).2
  intro i g
  rw [← Real.norm_eq_abs]
  exact ((s.T i).le_opNorm g).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

theorem controlled (b : Y) :
    (tests o c).gamma = (tests o c).gammaSigned ∧
    (tests o c).gamma = (p.d:ℝ)*(slice o c).cIso p.d b - 1 ∧
    (tests o c).gamma ≤ (p.d:ℝ)*(2*p.L)+1 := by
  letI : Nonempty (Iso p.d v) := ⟨base c b⟩
  letI : Nontrivial (P o) := ⟨unit o,0,fun h => by
    have he := unit_norm o
    rw [h,norm_zero] at he
    exact zero_ne_one he⟩
  refine ⟨(tests o c).nonnegative_eq_signed,(tests o c).exact_offset b,?_⟩
  rw [Parseval.Slice.Tests.gamma_peak]
  exact bound_peak (slice o c) _ (T_bound o c.axis)

section Markov
attribute [local instance] Orbit.invariant
variable (a : Orbit p v e)
def realization (c : Columns p v e) :
    LinearBounds.Realization (F := F X) (G := F Y) (Y := F Y) (slice (ofOrbit a c.axis) c) p.d (sumMap e a.measurable)
      a.marginals.mean a.marginals.weighted where
  μ a := expectation a.law
  h := expectation (a.H c.axis)
  iso := isotropic a c.axis
  realize g := by
    obtain ⟨f,rfl⟩ := (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict (S (ofOrbit a c.axis)))) g
    exact ⟨f.val,rfl,fun i => T_eval (ofOrbit a c.axis) c.axis i f⟩

theorem package (b : Y) :
    (tests (ofOrbit a c.axis) c).gamma = (tests (ofOrbit a c.axis) c).gammaSigned ∧
    (tests (ofOrbit a c.axis) c).gamma = (p.d:ℝ)*(slice (ofOrbit a c.axis) c).cIso p.d b - 1 ∧
    (p.n = 2 → (tests (ofOrbit a c.axis) c).gamma ≤ min (5*(p.d:ℝ)+1) (3*(p.d:ℝ)+13)) ∧
    (p.n = 1 → (tests (ofOrbit a c.axis) c).gamma ≤ min (6*(p.d:ℝ)+1) (4*(p.d:ℝ)+9)) := by
  letI : Nonempty (Iso p.d v) := ⟨base c b⟩
  letI : Nontrivial (P (ofOrbit a c.axis)) := ⟨unit (ofOrbit a c.axis),0,fun h => by
    have he := unit_norm (ofOrbit a c.axis)
    rw [h,norm_zero] at he
    exact zero_ne_one he⟩
  exact LinearBounds.package p (tests (ofOrbit a c.axis) c) a.marginals (realization a c) b

end Markov
end ProjectiveMomentLifting.Realized
