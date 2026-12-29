import ProjectiveMomentLifting.Selection

noncomputable section
namespace ProjectiveMomentLifting.Variation

open CountableLift Borel Selection

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (A : Tests X E) (σ : E →L[ℝ] ℝ)

def cut (f : E) : Set X := {x | 0 ≤ A.eval x f}

theorem cut_measurable (f : E) : MeasurableSet (cut A f) :=
  measurableSet_le measurable_const (A.measurable f)

/-- One step of uniform binary approximation. -/
def step (f : E) : E :=
  (‖f‖ / 2) • (A.ind (cut A f) - A.ind (cut A f)ᶜ)

theorem half_error (f : E) : ‖f - step A f‖ ≤ ‖f‖ / 2 := by
  apply A.uniform _ _ (by positivity)
  intro x
  have hx := A.bounded x f
  rw [Real.norm_eq_abs,abs_le] at hx
  have hs := cut_measurable A f
  rw [step,map_sub,map_smul,map_sub,A.spec _ hs,A.spec _ hs.compl,smul_eq_mul,
    Real.norm_eq_abs,abs_le]
  by_cases h : x ∈ cut A f
  · rw [Set.indicator_of_mem h,Set.indicator_of_not_mem (show x ∉ (cut A f)ᶜ from fun hn => hn h)]
    change 0 ≤ A.eval x f at h
    constructor <;> linarith
  · rw [Set.indicator_of_not_mem h,Set.indicator_of_mem (Set.mem_compl h)]
    change ¬ 0 ≤ A.eval x f at h
    constructor <;> linarith

def splitMass (s : Set X) : ℝ := |σ (A.ind s)| + |σ (A.ind sᶜ)|

theorem step_bound (f : E) : ‖σ (step A f)‖ ≤ splitMass A σ (cut A f) * (‖f‖ / 2) := by
  rw [step,map_smul,map_sub,smul_eq_mul,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ ‖f‖ / 2 by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)

/-- The residual carries only half the operator norm. Absorbing it
gives the sharp constant without taking a limit of simple functions. -/
theorem norm_le_binary {C : ℝ} (h : ∀ s, MeasurableSet s → splitMass A σ s ≤ C) :
    ‖σ‖ ≤ C := by
  have hc : 0 ≤ C := (show 0 ≤ splitMass A σ ∅ from
    add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h ∅ MeasurableSet.empty)
  have hn : ‖σ‖ ≤ (‖σ‖ + C) / 2 := by
    apply σ.opNorm_le_bound (by positivity)
    intro f
    calc
      ‖σ f‖ = ‖σ (f - step A f) + σ (step A f)‖ := by rw [← map_add,sub_add_cancel]
      _ ≤ ‖σ (f - step A f)‖ + ‖σ (step A f)‖ := norm_add_le _ _
      _ ≤ ‖σ‖ * (‖f‖ / 2) + C * (‖f‖ / 2) :=
        add_le_add ((σ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (half_error A f) (norm_nonneg _)))
          ((step_bound A σ f).trans
            (mul_le_mul_of_nonneg_right (h _ (cut_measurable A f)) (by positivity)))
      _ = _ := by ring
  linarith

/-- Finite measurable partitions; empty cells are harmless. -/
def partitionValues : Set ℝ :=
  {r | ∃ (n : ℕ) (s : Fin n → Set X), (∀ i, MeasurableSet (s i)) ∧
    Pairwise (Function.onFun Disjoint s) ∧ (⋃ i, s i) = Set.univ ∧
    r = ∑ i, |σ (A.ind (s i))|}

theorem split_mem {s : Set X} (hs : MeasurableSet s) :
    splitMass A σ s ∈ partitionValues A σ := by
  let t : Fin 2 → Set X := fun i => if i = 0 then s else sᶜ
  refine ⟨2,t,?_,?_,?_,?_⟩
  · intro i
    unfold t
    split
    · exact hs
    · exact hs.compl
  · intro i j hij
    change Disjoint (t i) (t j)
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by omega
      simp [t,hi,hj,Set.disjoint_left]
    · have hj : j = 0 := by omega
      simp [t,hi,hj,Set.disjoint_left]
  · apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ s
    · exact Set.mem_iUnion.mpr ⟨0,by simp [t,hx]⟩
    · exact Set.mem_iUnion.mpr ⟨1,by simp [t,hx]⟩
  · simp [splitMass,Fin.sum_univ_two,t]

theorem partition_lub : IsLUB (partitionValues A σ) ‖σ‖ := by
  constructor
  · rintro _ ⟨n,s,hm,hd,_,rfl⟩
    exact variation A σ s hm hd Finset.univ
  · intro C hC
    exact norm_le_binary A σ fun _ hs => hC (split_mem A σ hs)

theorem binary_lub :
    IsLUB {r | ∃ s, MeasurableSet s ∧ r = splitMass A σ s} ‖σ‖ := by
  constructor
  · rintro _ ⟨s,hs,rfl⟩
    exact (partition_lub A σ).1 (split_mem A σ hs)
  · intro C hC
    exact norm_le_binary A σ fun s hs => hC ⟨s,hs,rfl⟩

theorem norm_eq_partition_sup : ‖σ‖ = sSup (partitionValues A σ) := by
  have hn : (partitionValues A σ).Nonempty :=
    ⟨_,split_mem A σ (MeasurableSet.empty)⟩
  exact ((partition_lub A σ).csSup_eq hn).symm

theorem norm_le_partitions {C : ℝ}
    (h : ∀ (n : ℕ) (s : Fin n → Set X), (∀ i, MeasurableSet (s i)) →
      Pairwise (Function.onFun Disjoint s) → (⋃ i, s i) = Set.univ →
      ∑ i, |σ (A.ind (s i))| ≤ C) : ‖σ‖ ≤ C := by
  apply (partition_lub A σ).2
  rintro _ ⟨n,s,hm,hd,hc,rfl⟩
  exact h n s hm hd hc

variable {Q : Submodule ℝ (F X)}

theorem tv_le_partitions (μ : measures Q) {C : ℝ}
    (h : ∀ (n : ℕ) (s : Fin n → Set X), (∀ i, MeasurableSet (s i)) →
      Pairwise (Function.onFun Disjoint s) → (⋃ i, s i) = Set.univ →
      ∑ i, |μ.val (indicator (s i))| ≤ C) :
    tv (F X) μ.val ≤ C :=
  norm_le_partitions (tests X) μ.val h

theorem tv_eq_partition_sup (μ : measures Q) :
    tv (F X) μ.val = sSup (partitionValues (tests X) μ.val) :=
  norm_eq_partition_sup (tests X) μ.val

theorem tv_le_iff (μ : measures Q) {C : ℝ} :
    tv (F X) μ.val ≤ C ↔
      ∀ (ι : Type) (s : ι → Set X), (∀ i, MeasurableSet (s i)) →
        Pairwise (Function.onFun Disjoint s) → ∀ t : Finset ι,
          ∑ i ∈ t, |μ.val (indicator (s i))| ≤ C := by
  constructor
  · intro h _ s hm hd t
    exact (partitions μ s hm hd t).trans h
  · intro h
    exact tv_le_partitions μ fun n s hm hd _ => h (Fin n) s hm hd Finset.univ

theorem tv_eq_binary_sup (μ : measures Q) :
    tv (F X) μ.val =
      sSup {r | ∃ s : Set X, MeasurableSet s ∧
        r = |μ.val (indicator s)| + |μ.val (indicator sᶜ)|} := by
  have hn : {r | ∃ s, MeasurableSet s ∧ r = splitMass (tests X) μ.val s}.Nonempty :=
    ⟨_,∅,MeasurableSet.empty,rfl⟩
  exact ((binary_lub (tests X) μ.val).csSup_eq hn).symm


theorem complement_sum {s : Set X} (hs : MeasurableSet s) :
    indicator s + indicator sᶜ = one X := by
  apply Borel.ext
  intro x
  change (tests X).eval x ((tests X).ind s + (tests X).ind sᶜ) = 1
  rw [map_add,(tests X).spec _ hs,(tests X).spec _ hs.compl]
  by_cases hx : x ∈ s <;> simp [hx]

theorem zero_mass_split (μ : measures Q) (hμ : μ.val (one X) = 0)
    {s : Set X} (hs : MeasurableSet s) :
    splitMass (tests X) μ.val s = 2 * |μ.val (indicator s)| := by
  have h : μ.val (indicator s) + μ.val (indicator sᶜ) = 0 := by
    rw [← map_add, complement_sum hs, hμ]
  change |μ.val (indicator s)| + |μ.val (indicator sᶜ)| = _
  rw [eq_neg_of_add_eq_zero_right h,abs_neg,two_mul]

theorem zero_mass_tv (μ : measures Q) (hμ : μ.val (one X) = 0) :
    IsLUB {r | ∃ s : Set X, MeasurableSet s ∧ r = |μ.val (indicator s)|}
      (tv (F X) μ.val / 2) := by
  constructor
  · rintro _ ⟨s,hs,rfl⟩
    have h : splitMass (tests X) μ.val s ≤ tv (F X) μ.val :=
      (partition_lub (tests X) μ.val).1 (split_mem (tests X) μ.val hs)
    rw [zero_mass_split μ hμ hs] at h
    linarith
  · intro C hC
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply norm_le_binary (tests X) μ.val
    intro s hs
    rw [zero_mass_split μ hμ hs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC ⟨s,hs,rfl⟩) (by norm_num)

/-- Iterating the same two-cell approximation produces a finite linear
combination of measurable indicators with geometric uniform error. -/
theorem simple_approximation (f : E) (n : ℕ) :
    ∃ g ∈ Submodule.span ℝ {u : E | ∃ s : Set X, MeasurableSet s ∧ u = A.ind s},
      ‖f - g‖ ≤ (1 / 2 : ℝ)^n * ‖f‖ := by
  let P := Submodule.span ℝ {u : E | ∃ s : Set X, MeasurableSet s ∧ u = A.ind s}
  induction n with
  | zero => exact ⟨0,P.zero_mem,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih
    have hs := cut_measurable A (f - g)
    have hm : step A (f - g) ∈ P :=
      P.smul_mem _ (P.sub_mem (Submodule.subset_span ⟨_,hs,rfl⟩)
        (Submodule.subset_span ⟨_,hs.compl,rfl⟩))
    refine ⟨g + step A (f - g),P.add_mem hg hm,?_⟩
    rw [← sub_sub,pow_succ]
    refine (half_error A (f - g)).trans ?_
    linarith only [he]

end ProjectiveMomentLifting.Variation
