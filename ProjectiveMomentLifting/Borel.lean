import ProjectiveMomentLifting.CountableLift
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Probability.Kernel.MeasurableLIntegral

noncomputable section
namespace ProjectiveMomentLifting.Borel

open MeasureTheory ProbabilityTheory

/-- Only the sup norm uses this discrete copy. Measurability always refers
to the original measurable space, without any compatibility requirement. -/
def Point (X : Type*) := X

instance (X : Type*) : TopologicalSpace (Point X) := ⊥
instance (X : Type*) : DiscreteTopology (Point X) := ⟨rfl⟩

def point {X : Type*} (x : X) : Point X := x

def measurableSubmodule (X : Type*) [MeasurableSpace X] :
    Submodule ℝ (BoundedContinuousFunction (Point X) ℝ) where
  carrier := {g | Measurable (fun x : X => g (point x))}
  zero_mem' := measurable_const
  add_mem' := fun {_ _} hf hg => Measurable.add hf hg
  smul_mem' := fun c _ hf => (measurable_const (a := c)).mul hf

abbrev F (X : Type*) [MeasurableSpace X] := ↥(measurableSubmodule X)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def value (g : F X) (x : X) : ℝ := g.val (point x)

theorem measurable_value (g : F X) : Measurable (value g) := g.property

theorem value_bound (g : F X) (x : X) : ‖value g x‖ ≤ ‖g‖ :=
  g.val.norm_coe_le_norm (point x)

theorem uniform_bound (g : F X) {C : ℝ} (hc : 0 ≤ C) (h : ∀ x, ‖value g x‖ ≤ C) :
    ‖g‖ ≤ C := (BoundedContinuousFunction.norm_le hc).2 h

theorem ext {g h : F X} (he : ∀ x, value g x = value h x) : g = h :=
  Subtype.ext (BoundedContinuousFunction.ext he)

def pack (g : X → ℝ) (hg : Measurable g) (C : ℝ) (hc : ∀ x, ‖g x‖ ≤ C) : F X :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (α := Point X) g C hc,hg⟩

theorem value_pack (g : X → ℝ) (hg : Measurable g) (C : ℝ) (hc : ∀ x, ‖g x‖ ≤ C)
    (x : X) : value (pack g hg C hc) x = g x := rfl

def one (X : Type*) [MeasurableSpace X] : F X :=
  pack (fun _ => 1) measurable_const 1 (by simp)

def indicator (s : Set X) : F X := by
  classical
  exact if hs : MeasurableSet s then
    pack (s.indicator (fun _ => 1)) (measurable_const.indicator hs) 1 (by
      intro x
      by_cases hx : x ∈ s <;> simp [hx])
    else 0

def tests (X : Type*) [MeasurableSpace X] : CountableLift.Tests X (F X) where
  eval x := {
    toFun := fun g => value g x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  measurable := measurable_value
  bounded := fun x g => value_bound g x
  uniform := fun g _ => uniform_bound g
  ind := indicator
  spec := by
    intro s hs x
    unfold indicator
    rw [dif_pos hs]
    rfl

theorem integrable_value (g : F Y) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable (value g) μ :=
  (integrable_const ‖g‖).mono' (measurable_value g).aestronglyMeasurable
    (Filter.Eventually.of_forall (value_bound g))

variable (κ : Kernel X Y) [IsMarkovKernel κ]

theorem measurable_average (g : F Y) :
    Measurable (fun x => ∫ y, value g y ∂κ x) := by
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_value g (κ _))]
  exact ((measurable_value g).ennreal_ofReal.lintegral_kernel (κ := κ)).ennreal_toReal.sub
    ((measurable_value g).neg.ennreal_ofReal.lintegral_kernel (κ := κ)).ennreal_toReal

theorem average_bound (g : F Y) (x : X) :
    ‖∫ y, value g y ∂κ x‖ ≤ ‖g‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := κ x)
    (Filter.Eventually.of_forall (value_bound g))
  simpa using h

def average (g : F Y) : F X :=
  pack (fun x => ∫ y, value g y ∂κ x) (measurable_average κ g) ‖g‖ (average_bound κ g)

theorem average_apply (g : F Y) (x : X) :
    value (average κ g) x = ∫ y, value g y ∂κ x := rfl

theorem average_contraction (g : F Y) : ‖average κ g‖ ≤ ‖g‖ :=
  uniform_bound _ (norm_nonneg _) (average_bound κ g)

def averageLinear (κ : Kernel X Y) [IsMarkovKernel κ] : F Y →ₗ[ℝ] F X where
  toFun := average κ
  map_add' g h := by
    apply ext
    intro x
    exact integral_add (integrable_value g (κ x)) (integrable_value h (κ x))
  map_smul' c g := by
    apply ext
    intro x
    exact integral_smul c (value g) (μ := κ x)

def operator (κ : Kernel X Y) [IsMarkovKernel κ] : F Y →L[ℝ] F X :=
  ⟨averageLinear κ, by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro g h
    rw [NNReal.coe_one,one_mul]
    refine le_trans (dist_eq_norm (average κ g) (average κ h)).le ?_
    refine le_trans ?_ (dist_eq_norm g h).ge
    have he : average κ g - average κ h = average κ (g - h) := by
      apply ext
      intro x
      exact (integral_sub (integrable_value g (κ x)) (integrable_value h (κ x))).symm
    rw [he]
    exact average_contraction κ _⟩

theorem operator_apply (g : F Y) (x : X) :
    value (operator κ g) x = ∫ y, value g y ∂κ x := rfl

theorem operator_one : operator κ (one Y) = one X := by
  apply ext
  intro x
  change (∫ _y : Y, (1 : ℝ) ∂κ x) = 1
  simp

def law (κ : Kernel X Y) [IsMarkovKernel κ] : Grouped.Law (one Y) (one X) where
  op := operator κ
  unit := operator_one κ
  bound := average_contraction κ

theorem law_kernel : CountableLift.Kernel (tests X) (tests Y) (law κ).op :=
  fun x => ⟨κ x,inferInstance,fun _ => rfl⟩

theorem law_indicator (s : Set Y) (hs : MeasurableSet s) (x : X) :
    (tests X).eval x ((law κ).op ((tests Y).ind s)) = (κ x).real s := by
  change (∫ y, (tests Y).eval y ((tests Y).ind s) ∂κ x) = _
  simp_rw [(tests Y).spec s hs]
  rw [integral_indicator hs]
  simp

theorem law_strips {g : Finset ℕ → F Y} {h : F Y}
    (hs : CountableLift.Strips (tests Y) g h) :
    CountableLift.Strips (tests X) (fun s => (law κ).op (g s)) ((law κ).op h) :=
  CountableLift.kernel_limit (tests X) (tests Y) (law_kernel κ) hs

/-- Precomposition by a Markov operator preserves the convergence
criterion used for countable additivity. -/
theorem regular_comp (σ : F X →L[ℝ] ℝ) (hs : CountableLift.Regular (tests X) σ) :
    CountableLift.Regular (tests Y) (σ.comp (law κ).op) :=
  fun _ _ hg => hs _ _ (law_strips κ hg)

theorem countable_comp (σ : F X →L[ℝ] ℝ) (hs : CountableLift.Regular (tests X) σ)
    (s : ℕ → Set Y) (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => σ ((law κ).op (indicator (s i))))
      (σ ((law κ).op (indicator (⋃ i, s i)))) :=
  CountableLift.countable_additivity (tests Y) _ (regular_comp κ σ hs) s hm hd

theorem closed_tests (X : Type*) [MeasurableSpace X] :
    IsClosed (measurableSubmodule X : Set (BoundedContinuousFunction (Point X) ℝ)) := by
  apply IsSeqClosed.isClosed
  intro u g hu hg
  change Measurable (fun x : X => g (point x))
  apply measurable_of_tendsto_metrizable (f := fun n x => u n (point x)) (fun n => hu n)
  exact tendsto_pi_nhds.mpr fun x =>
    (BoundedContinuousFunction.continuous_eval_const (x := point x)).continuousAt.tendsto.comp hg

instance complete (X : Type*) [MeasurableSpace X] : CompleteSpace (F X) :=
  (closed_tests X).completeSpace_coe

end ProjectiveMomentLifting.Borel
