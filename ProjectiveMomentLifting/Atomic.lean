import ProjectiveMomentLifting.Matching

noncomputable section
namespace ProjectiveMomentLifting.Atomic
open Transport Matching MeasureTheory
open scoped ENNReal

variable {K : Type*} [RCLike K] {n : ℕ}

local instance : MeasurableSpace (Bases K n) := borel _
local instance : BorelSpace (Bases K n) := ⟨rfl⟩

abbrev Law (K : Type*) [RCLike K] (n : ℕ) := Measure (Bases K n)

section Lists
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

def atoms : List α → Measure α
  | [] => 0
  | x :: xs => Measure.dirac x + atoms xs

instance finite_atoms (xs : List α) : IsFiniteMeasure (atoms xs) := by
  induction xs with
  | nil => rw [atoms]; infer_instance
  | cons x xs ih => rw [atoms]; infer_instance

theorem integrable_atoms (xs : List α) (f : α → ℝ) : Integrable f (atoms xs) := by
  induction xs with
  | nil => simp [atoms]
  | cons x xs ih =>
    rw [atoms]
    exact integrable_dirac.add_measure ih

theorem integral_atoms (xs : List α) (f : α → ℝ) :
    (∫ x, f x ∂atoms xs) = (xs.map f).sum := by
  induction xs with
  | nil => simp [atoms]
  | cons x xs ih =>
    rw [atoms, integral_add_measure integrable_dirac (integrable_atoms xs f), integral_dirac, ih]
    rfl

end Lists

def batch (K : Type*) [RCLike K] (n : ℕ) (l : List Frame) : Law K n :=
  (6 : ℝ≥0∞)⁻¹ • atoms (l.map (atom K n))

instance finite_batch (l : List Frame) : IsFiniteMeasure (batch K n l) := by
  constructor
  rw [batch, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

abbrev pos (K : Type*) [RCLike K] (n : ℕ) := batch K n (plus positive positive)
abbrev neg (K : Type*) [RCLike K] (n : ℕ) := batch K n (minus positive positive)

theorem batch_eval (l : List Frame) (F : Bases K n → ℝ) :
    (∫ b, F b ∂batch K n l) = (l.map (fun r => F (atom K n r))).sum / 6 := by
  rw [batch, integral_smul_measure, integral_atoms, List.map_map]
  simp [Function.comp_def, div_eq_mul_inv, mul_comm]

theorem difference (F : Bases K n → ℝ) :
    (∫ b, F b ∂pos K n) - (∫ b, F b ∂neg K n) = plan F := by
  rw [pos, neg, batch_eval, batch_eval, ← sub_div]
  rfl

theorem cancellation (g : (Index n → K) → ℝ) :
    (∫ b, basisSum b.val g ∂pos K n) - (∫ b, basisSum b.val g ∂neg K n) =
      target positive (g ∘ embed K n) :=
  (difference _).trans (plan_transport g)

theorem batch_mass (l : List Frame) :
    (batch K n l).real Set.univ = (l.length : ℝ) / 6 := by
  simpa [List.map_const'] using batch_eval l (fun _ : Bases K n => (1:ℝ))

theorem masses (K : Type*) [RCLike K] (n : ℕ) :
    (pos K n).real Set.univ = 3/2 ∧ (neg K n).real Set.univ = 3/2 := by
  rw [pos, neg, batch_mass, batch_mass, (counts positive positive).1,
    (counts positive positive).2]
  norm_num

def mass (μ ν : Law K n) := μ.real Set.univ + ν.real Set.univ

theorem total (K : Type*) [RCLike K] (n : ℕ) : mass (pos K n) (neg K n) = 3 := by
  rw [mass, (masses K n).1, (masses K n).2]
  norm_num

/-- Only continuous tests invariant under unit scalars are required. -/
def Matches (μ ν : Law K n) : Prop :=
  ∀ g : (Index n → K) → ℝ, Continuous g → (∀ z : K, ‖z‖ = 1 → ∀ x, g (z • x) = g x) →
    (∫ b, basisSum b.val g ∂μ) - (∫ b, basisSum b.val g ∂ν) =
      target positive (g ∘ embed K n)

theorem matches_pair (K : Type*) [RCLike K] (n : ℕ) :
    Matches (pos K n) (neg K n) := fun g _ _ => cancellation g

theorem comparison (μ ν : Law K n) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Matches μ ν) : mass μ ν ∈ ProjectiveCosts K n := by
  refine ⟨fun F => (∫ b, F b ∂μ) - (∫ b, F b ∂ν), ?_⟩
  intro g hc hp
  refine ⟨h g hc hp, ?_⟩
  intro m _ hb
  have bound (ρ : Law K n) [IsFiniteMeasure ρ] :
      |∫ b, basisSum b.val g ∂ρ| ≤ m * ρ.real Set.univ := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun b => by simpa using hb b
  refine (abs_sub _ _).trans ((add_le_add (bound μ) (bound ν)).trans ?_)
  unfold mass
  exact le_of_eq (by ring)

theorem lower_real (μ ν : Law ℝ n) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Matches μ ν) : 3 ≤ mass μ ν :=
  (exact_real n).2 (comparison μ ν h)

theorem lower_complex (μ ν : Law ℂ n) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Matches μ ν) : 3 ≤ mass μ ν :=
  (exact_complex n).2 (comparison μ ν h)



local instance : MeasurableSpace (Index n → K) := borel _
local instance : BorelSpace (Index n → K) := ⟨rfl⟩

def row (i : Index n) (b : Bases K n) := b.val i

theorem row_measurable (i : Index n) : Measurable (row (K := K) i) :=
  ((continuous_apply i).comp continuous_subtype_val).measurable

def marginal (μ : Law K n) : Measure (Index n → K) :=
  ∑ i, μ.map (row i)

instance finite_marginal (μ : Law K n) [IsFiniteMeasure μ] :
    IsFiniteMeasure (marginal μ) := by
  unfold marginal
  infer_instance

def triangle (K : Type*) [RCLike K] (n : ℕ) (u : Trine) : Measure (Index n → K) :=
  (3 : ℝ≥0∞)⁻¹ • atoms [embed K n (pureRow u.x), embed K n (pureRow u.y),
    embed K n (pureRow u.z)]

instance finite_triangle (u : Trine) : IsFiniteMeasure (triangle K n u) := by
  constructor
  rw [triangle, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

theorem scaled_indicator {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (l : List α) (s : Set α) (c : ℝ≥0∞) :
    (c • atoms l).real s = ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂(c • atoms l) := by
  have h : (atoms l).real s = ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂atoms l := by
    induction l with
    | nil => simp [atoms]
    | cons x l ih =>
      rw [atoms, measureReal_add_apply, integral_add_measure integrable_dirac
        (integrable_atoms _ _), integral_dirac, ih]
      by_cases hx : x ∈ s <;> simp [measureReal_def, Measure.dirac_apply', hx, Set.indicator]
  rw [integral_smul_measure, ← h, measureReal_def, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul]
  rfl

theorem triangle_eval (u : Trine) (s : Set (Index n → K)) :
    (triangle K n u).real s =
      average u (s.indicator (fun _ => (1:ℝ)) ∘ embed K n) := by
  rw [triangle, scaled_indicator, integral_smul_measure, integral_atoms]
  simp [average]
  ring

theorem marginal_eval (l : List Frame) (s : Set (Index n → K)) (hs : MeasurableSet s) :
    (marginal (batch K n l)).real s =
      ∫ b, basisSum b.val (s.indicator (fun _ => (1:ℝ))) ∂batch K n l := by
  unfold basisSum
  have hi (i : Index n) : Integrable
      (fun b : Bases K n => s.indicator (fun _ => (1:ℝ)) (b.val i)) (batch K n l) :=
    (integrable_atoms _ _).smul_measure (by simp)
  rw [integral_finset_sum Finset.univ (fun i _ => hi i)]
  rw [measureReal_def, marginal, Measure.finset_sum_apply, ENNReal.toReal_sum
    (fun i _ => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_apply (row_measurable i) hs]
  exact scaled_indicator _ (row i ⁻¹' s) _

/-- Equality of positive measures, with the negative terms moved across. -/
theorem marginal_identity (K : Type*) [RCLike K] (n : ℕ) :
    marginal (pos K n) + triangle K n positive.rotate =
      marginal (neg K n) + triangle K n positive := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (_ : Measure (Index n → K)).real s = (_ : Measure (Index n → K)).real s
  rw [measureReal_add_apply, measureReal_add_apply, triangle_eval, triangle_eval,
    pos, neg, marginal_eval _ _ hs, marginal_eval _ _ hs]
  have h := cancellation (s.indicator (fun _ => (1:ℝ)))
  unfold target pos neg at h
  linarith only [h]



theorem atoms_null {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Set α) (l : List α) (h : ∀ x ∈ l, x ∉ s) : atoms l s = 0 := by
  induction l with
  | nil => simp [atoms]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp [atoms, Measure.dirac_apply', hx, ht]

theorem separated (K : Type*) [RCLike K] (n : ℕ) :
    (pos K n).MutuallySingular (neg K n) := by
  let s := {b : Bases K n | signTest b = -1}
  have hs : MeasurableSet s := by
    have hc (j : Index n) : Continuous (fun b : Bases K n =>
        RCLike.re (b.val (.inl 0) j)) :=
      RCLike.continuous_re.comp ((continuous_apply j).comp
        ((continuous_apply _).comp continuous_subtype_val))
    have he : s = {b : Bases K n | RCLike.re (b.val (.inl 0) (.inl 0)) = 0} ∪
        {b : Bases K n | (RCLike.re (b.val (.inl 0) (.inl 0)))^2 =
          3 * (RCLike.re (b.val (.inl 0) (.inl 1)))^2} := by
      ext b
      simp only [s, Set.mem_setOf_eq, signTest, Set.mem_union]
      split <;> norm_num [*]
    rw [he]
    exact ((isClosed_eq (hc _) continuous_const).union
      (isClosed_eq ((hc _).pow 2) (continuous_const.mul ((hc _).pow 2)))).measurableSet
  refine ⟨s,hs,?_,?_⟩
  all_goals
    simp only [pos, neg, batch, Measure.smul_apply, smul_eq_mul]
    apply mul_eq_zero_of_right
    apply atoms_null
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := labels
    simp only [plus, minus, side, pairA, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.forall_mem_cons, List.not_mem_nil, s, Set.mem_compl_iff,
      Set.mem_setOf_eq, sign_atom, A, B, Trine.rotate, Trine.cycle, positive,
      pureRow, small, label_scale, h₁,h₂,h₃,h₄,h₅,h₆]
    norm_num



theorem row_norm (b : Bases K n) (i : Index n) : ‖row i b‖ ≤ 1 := by
  have h := b.property i i
  have he : ∑ j, ‖b.val i j‖^2 = (1:ℝ) := by
    simp only [if_pos rfl, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum] at h
    simpa only [RCLike.ofReal_re, RCLike.one_re, if_true] using congrArg RCLike.re h
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have hj : ‖b.val i j‖^2 ≤ (1:ℝ) := by
    rw [← he]
    exact Finset.single_le_sum (f := fun k => ‖b.val i k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  change ‖b.val i j‖ ≤ 1
  nlinarith

theorem marginal_integral [ProperSpace K] (μ : Law K n) [IsFiniteMeasure μ]
    (g : (Index n → K) → ℝ) (hc : Continuous g) :
    Integrable g (marginal μ) ∧
      (∫ x, g x ∂marginal μ) = ∫ b, basisSum b.val g ∂μ := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Index n → K) 1).image hc).isBounded.exists_norm_le
  have hi (i : Index n) : Integrable (g ∘ row i) μ := by
    apply (integrable_const C).mono' (hc.measurable.comp (row_measurable i)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro b
    exact hC _ ⟨_, by simpa [Metric.mem_closedBall] using row_norm b i, rfl⟩
  have hm (i : Index n) : Integrable g (μ.map (row i)) :=
    (integrable_map_measure hc.aestronglyMeasurable
      (row_measurable i).aemeasurable).mpr (hi i)
  refine ⟨integrable_finset_sum_measure.mpr (fun i _ => hm i), ?_⟩
  unfold marginal basisSum
  rw [integral_finset_sum_measure (fun i _ => hm i)]
  change _ = ∫ b, ∑ i, (g ∘ row i) b ∂μ
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map (row_measurable i).aemeasurable hc.aestronglyMeasurable

theorem triangle_integral (u : Trine) (g : (Index n → K) → ℝ) :
    Integrable g (triangle K n u) ∧
    (∫ x, g x ∂triangle K n u) = average u (g ∘ embed K n) := by
  refine ⟨(integrable_atoms _ _).smul_measure (by simp), ?_⟩
  rw [triangle, integral_smul_measure, integral_atoms]
  simp [average]
  ring

def Lifts (μ ν : Law K n) : Prop :=
  marginal μ + triangle K n positive.rotate = marginal ν + triangle K n positive

theorem Lifts.matches [ProperSpace K] {μ ν : Law K n} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : Lifts μ ν) : Matches μ ν := by
  intro g hc _
  have eq := congrArg (fun ρ : Measure (Index n → K) => ∫ x, g x ∂ρ) h
  obtain ⟨hp,ep⟩ := marginal_integral μ g hc
  obtain ⟨hm,em⟩ := marginal_integral ν g hc
  obtain ⟨ht,et⟩ := triangle_integral positive g
  obtain ⟨hu,eu⟩ := triangle_integral positive.rotate g
  dsimp only at eq
  rw [integral_add_measure hp hu, integral_add_measure hm ht, ep, em, eu, et] at eq
  unfold target
  linarith only [eq]

def Costs (K : Type*) [RCLike K] (n : ℕ) : Set ℝ :=
  {c | ∃ μ ν : Law K n, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    Lifts μ ν ∧ mass μ ν = c}

theorem attain (K : Type*) [RCLike K] (n : ℕ) : 3 ∈ Costs K n :=
  ⟨pos K n, neg K n, inferInstance, inferInstance, marginal_identity K n, total K n⟩

theorem exact_costs (n : ℕ) : IsLeast (Costs ℝ n) 3 ∧ IsLeast (Costs ℂ n) 3 := by
  refine ⟨⟨attain _ _, ?_⟩, ⟨attain _ _, ?_⟩⟩
  · rintro _ ⟨μ,ν,hμ,hν,h,rfl⟩
    exact lower_real μ ν h.matches
  · rintro _ ⟨μ,ν,hμ,hν,h,rfl⟩
    exact lower_complex μ ν h.matches

end ProjectiveMomentLifting.Atomic
