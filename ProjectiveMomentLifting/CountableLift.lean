import ProjectiveMomentLifting.Grouped
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace ProjectiveMomentLifting.CountableLift
open MeasureTheory Filter Topology Grouped
variable {X Y F G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A uniform test space containing all measurable indicators. -/
structure Tests (X : Type*) [MeasurableSpace X] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  eval : X → F →ₗ[ℝ] ℝ
  measurable : ∀ f, Measurable (fun x => eval x f)
  bounded : ∀ x f, ‖eval x f‖ ≤ ‖f‖
  uniform : ∀ f C, 0 ≤ C → (∀ x, ‖eval x f‖ ≤ C) → ‖f‖ ≤ C
  ind : Set X → F
  spec : ∀ s, MeasurableSet s → ∀ x, eval x (ind s) = s.indicator (fun _ => 1) x

variable (A : Tests X F) (B : Tests Y G)

def Strips (A : Tests X F) (f : Finset ℕ → F) (g : F) :=
  (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) ∧
  ∀ x, Tendsto (fun s => A.eval x (f s)) atTop (𝓝 (A.eval x g))

def Regular (A : Tests X F) (σ : F →L[ℝ] ℝ) :=
  ∀ f g, Strips A f g → Tendsto (fun s => σ (f s)) atTop (𝓝 (σ g))

theorem integral_limit (μ : Measure X) [IsFiniteMeasure μ] {f : Finset ℕ → F} {g : F}
    (h : Strips A f g) :
    Tendsto (fun s => ∫ x, A.eval x (f s) ∂μ) atTop (𝓝 (∫ x, A.eval x g ∂μ)) := by
  obtain ⟨⟨C,hC⟩,ht⟩ := h
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun s => (A.measurable (f s)).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => (A.bounded x _).trans (hC s))
    (integrable_const C) (Eventually.of_forall ht)

theorem jordan (σ : F →L[ℝ] ℝ) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f, σ f = (∫ x, A.eval x f ∂μ) - ∫ x, A.eval x f ∂ν) : Regular A σ := by
  intro f g hf
  simp_rw [h]
  exact (integral_limit A μ hf).sub (integral_limit A ν hf)

def Kernel (A : Tests X F) (B : Tests Y G) (T : G →L[ℝ] F) :=
  ∀ x, ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
    ∀ g, A.eval x (T g) = ∫ y, B.eval y g ∂μ

theorem kernel_limit {T : G →L[ℝ] F} (h : Kernel A B T)
    {f : Finset ℕ → G} {g : G} (hf : Strips B f g) :
    Strips A (fun s => T (f s)) (T g) := by
  obtain ⟨C,hC⟩ := hf.1
  refine ⟨⟨‖T‖*C,fun s => (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _))⟩, ?_⟩
  intro x
  obtain ⟨μ,hμ,he⟩ := h x
  simp_rw [he]
  exact integral_limit B μ hf

theorem grouped_regular {p : Plan} {Q : Submodule ℝ F} {u : G} {e : F} {S : F →ₗ[ℝ] G}
    (m : Marginals p Q u e S) (ha : Kernel A B m.A.op) (hb : Kernel A B m.B.op)
    (σ : annihilator Q) (hσ : Regular A σ.val) : Regular B (m.split.lift σ) := by
  intro f g hf
  have h₁ := hσ _ _ (kernel_limit A B ha hf)
  have h₂ := hσ _ _ (kernel_limit A B hb hf)
  simp only [Split.lift, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
    Marginals.split, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    map_sub, map_smul, smul_eq_mul]
  exact h₁.sub (h₂.const_mul p.L)

theorem patch_regular {Q : Submodule ℝ F} {u : G} {e : F} {S : F →ₗ[ℝ] G}
    (m : Patch Q u e S) (ha : Kernel A B m.A.op) (hb : Kernel A B m.tail.op)
    (hc : Kernel A B m.pair.op)
    (σ : annihilator Q) (hσ : Regular A σ.val) : Regular B (m.split.lift σ) := by
  intro f g hf
  have h₁ := hσ _ _ (kernel_limit A B ha hf)
  have h₂ := hσ _ _ (kernel_limit A B hb hf)
  have h₃ := hσ _ _ (kernel_limit A B hc hf)
  simp only [Split.lift, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
    Patch.split, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, map_sub, map_smul, map_add, smul_eq_mul]
  exact (h₁.add h₂).sub (h₃.const_mul 2)

theorem disjoint_eval {ι : Type*} (s : ι → Set X) (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (t : Finset ι) (x : X)
    (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ‖A.eval x (∑ i ∈ t, w i • A.ind (s i))‖ ≤ 1 := by
  classical
  rw [map_sum]
  by_cases h : ∃ i ∈ t, x ∈ s i
  · obtain ⟨i,hit,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [map_smul, A.spec _ (hm _), Set.indicator_of_mem hi, smul_eq_mul, mul_one,
        Real.norm_eq_abs]
      exact hw _
    · intro j _ hji
      have hx : x ∉ s j := fun hj => Set.disjoint_left.mp (hd hji) hj hi
      rw [map_smul, A.spec _ (hm _), Set.indicator_of_not_mem hx, smul_zero]
    · intro hi'
      exact (hi' hit).elim
  · push_neg at h
    rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      rw [map_smul, A.spec _ (hm _), Set.indicator_of_not_mem (h i hi), smul_zero]

theorem variation (σ : F →L[ℝ] ℝ) {ι : Type*} (s : ι → Set X) (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (t : Finset ι) :
    ∑ i ∈ t, |σ (A.ind (s i))| ≤ ‖σ‖ := by
  let w := fun i => if 0 ≤ σ (A.ind (s i)) then (1:ℝ) else -1
  have hw (i) : |w i| ≤ 1 := by unfold w; split <;> norm_num
  have hn := A.uniform _ _ zero_le_one (fun x => disjoint_eval A s hm hd t x w hw)
  have he (i) : σ (w i • A.ind (s i)) = |σ (A.ind (s i))| := by
    rw [map_smul, smul_eq_mul]
    unfold w
    split
    · rw [one_mul, abs_of_nonneg ‹_›]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge ‹_›)]
  simp_rw [← he]
  rw [← map_sum]
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact (σ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hn))

theorem countable_additivity (σ : F →L[ℝ] ℝ) (hs : Regular A σ) (s : ℕ → Set X)
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => σ (A.ind (s i))) (σ (A.ind (⋃ i, s i))) := by
  classical
  have h : Strips A (fun t => ∑ i ∈ t, A.ind (s i)) (A.ind (⋃ i, s i)) := by
    refine ⟨⟨1, fun t => A.uniform _ _ zero_le_one (fun x => ?_)⟩, fun x => ?_⟩
    · simpa only [one_smul] using disjoint_eval A s hm hd t x (fun _ => 1) (by simp)
    · apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ ⋃ i, s i
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with t ht
        have hit : i ∈ t := ht (Finset.mem_singleton_self _)
        rw [A.spec _ (MeasurableSet.iUnion hm), Set.indicator_of_mem hx, map_sum,
          Finset.sum_eq_single_of_mem i hit]
        · rw [A.spec _ (hm _), Set.indicator_of_mem hi]
        · intro j _ hji
          have hn : x ∉ s j := fun hj => Set.disjoint_left.mp (hd hji) hj hi
          rw [A.spec _ (hm _), Set.indicator_of_not_mem hn]
      · filter_upwards with t
        rw [A.spec _ (MeasurableSet.iUnion hm), Set.indicator_of_not_mem hx, map_sum]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [A.spec _ (hm _), Set.indicator_of_not_mem (fun hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩))]
  simpa only [HasSum, map_sum] using hs _ _ h

end ProjectiveMomentLifting.CountableLift
