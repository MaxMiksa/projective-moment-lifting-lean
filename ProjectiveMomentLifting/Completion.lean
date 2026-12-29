import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A measurable first-row section for finite probability vectors. -/
noncomputable section
namespace ProjectiveMomentLifting.Completion

open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def energy (v : ι → ℝ) := ∑ i, v i ^ 2
def coeff (v : ι → ℝ) := 2 / energy v

/-- Total division makes the zero-vector branch exactly the identity. -/
def reflection (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (1 : Matrix ι ι ℝ) i j - coeff v * v i * v j

lemma reflection_apply (v : ι → ℝ) (i j : ι) :
    reflection v i j = (1 : Matrix ι ι ℝ) i j - coeff v * v i * v j := rfl

lemma reflection_zero : reflection (0 : ι → ℝ) = 1 := by
  ext i j
  simp [reflection_apply]

omit [DecidableEq ι] in
lemma coeff_eq (v : ι → ℝ) : coeff v ^ 2 * energy v = 2 * coeff v := by
  unfold coeff
  by_cases h : energy v = 0
  · simp [h]
  field_simp
  ring

lemma reflection_symm (v : ι → ℝ) (i j : ι) :
    reflection v i j = reflection v j i := by
  rw [reflection_apply, reflection_apply, one_apply, one_apply]
  by_cases h : i = j
  · subst j; rfl
  simp only [if_neg h, if_neg (Ne.symm h)]
  ring

theorem involution (v : ι → ℝ) : reflection v * reflection v = 1 := by
  ext i j
  let I : Matrix ι ι ℝ := 1
  have h (k : ι) :
      reflection v i k * reflection v k j =
        I i k * I k j - coeff v * v j * (I i k * v k) -
        coeff v * v i * (I k j * v k) +
        coeff v ^ 2 * (v i * v j) * v k ^ 2 := by
    rw [reflection_apply, reflection_apply]
    unfold I
    ring
  have u : (∑ k, I i k * I k j) = I i j := by
    rw [← Matrix.mul_apply]
    simp [I]
  have l : (∑ k, I i k * v k) = v i := by simp [I, one_apply]
  have r : (∑ k, I k j * v k) = v j := by simp [I, one_apply]
  rw [Matrix.mul_apply]
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, u,l,r]
  change I i j - _ - _ + _ * energy v = I i j
  linarith only [congrArg (fun t => t * (v i * v j)) (coeff_eq v)]

lemma reflection_star (v : ι → ℝ) : star (reflection v) = reflection v := by
  ext i j
  rw [Matrix.star_apply, star_trivial, reflection_symm]

theorem orthogonal (v : ι → ℝ) : reflection v ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, reflection_star, involution]

def axis (a : ι) : ι → ℝ := fun j => if a = j then 1 else 0

def householder (a : ι) (r : ι → ℝ) := reflection (axis a - r)

lemma aligned (a : ι) : householder a (axis a) = 1 := by
  rw [householder, sub_self, reflection_zero]

lemma axis_energy (a : ι) {r : ι → ℝ} (hr : energy r = 1) :
    energy (axis a - r) = 2 * (1 - r a) := by
  have h (i : ι) : (axis a i - r i)^2 =
      (if a = i then 1 - 2*r i else 0) + r i^2 := by
    unfold axis
    split <;> ring
  unfold energy at *
  simp only [Pi.sub_apply,h,sum_add_distrib,hr]
  simp
  ring

theorem first_row (a : ι) {r : ι → ℝ} (hr : energy r = 1) (j : ι) :
    householder a r a j = r j := by
  have he := axis_energy a hr
  by_cases hz : energy (axis a - r) = 0
  · have h := (Finset.sum_eq_zero_iff_of_nonneg
      (s := univ) (f := fun i => (axis a - r) i ^ 2)
      (fun i _ => sq_nonneg _)).mp hz j (mem_univ _)
    have h0 := sq_eq_zero_iff.mp h
    rw [householder, reflection_apply, coeff,hz,div_zero,zero_mul,zero_mul,sub_zero]
    simpa [axis,one_apply] using sub_eq_zero.mp h0
  have hc : coeff (axis a - r) * (axis a - r) a = 1 := by
    have ha : (axis a - r) a = 1 - r a := by simp [axis]
    rw [coeff,ha,div_mul_eq_mul_div,← he,div_self hz]
  rw [householder,reflection_apply,hc,one_mul,Pi.sub_apply,one_apply]
  unfold axis
  ring

/-- The canonical nonnegative square-root row. -/
def roots (p : ι → ℝ) := fun i => Real.sqrt (p i)

def complete (a : ι) (p : ι → ℝ) := householder a (roots p)

theorem prescribed_roots (a : ι) {p r : ι → ℝ}
    (total : ∑ i, p i = 1) (squares : ∀ i, r i ^ 2 = p i)
    (nonneg : ∀ i, 0 ≤ r i) :
    householder a r ∈ Matrix.orthogonalGroup ι ℝ ∧
      (∀ i, householder a r a i = r i) ∧ householder a r = complete a p := by
  have hr : energy r = 1 := by simp only [energy,squares,total]
  refine ⟨orthogonal _, first_row a hr, ?_⟩
  have eq : roots p = r := by
    funext i
    rw [roots, ← squares, Real.sqrt_sq (nonneg i)]
  rw [complete,eq]

theorem complete_orthogonal (a : ι) (p : ι → ℝ) :
    complete a p ∈ Matrix.orthogonalGroup ι ℝ := orthogonal _

theorem complete_row (a : ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (j : ι) :
    complete a p a j = Real.sqrt (p j) := by
  apply first_row
  exact (show ∑ i, Real.sqrt (p i) ^ 2 = 1 by simp only [Real.sq_sqrt (hp _),total])

theorem row_sq (a : ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (j : ι) :
    complete a p a j ^ 2 = p j := by
  rw [complete_row a hp total,Real.sq_sqrt (hp j)]

def complexify (M : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  M.map Complex.ofRealHom

def complexComplete (a : ι) (p : ι → ℝ) := complexify (complete a p)

theorem complex_unitary (a : ι) (p : ι → ℝ) :
    complexComplete a p ∈ Matrix.unitaryGroup ι ℂ := by
  have h : star (complexComplete a p) = complexComplete a p := by
    ext i j
    rw [Matrix.star_apply]
    change star (↑(complete a p j i) : ℂ) = ↑(complete a p i j)
    rw [Complex.star_def,Complex.conj_ofReal]
    exact congrArg Complex.ofReal (reflection_symm (axis a - roots p) j i)
  rw [Matrix.mem_unitaryGroup_iff,h,complexComplete,complexify,← Matrix.map_mul]
  unfold complete householder
  rw [involution]
  ext i j
  simp [one_apply]

theorem complex_row (a : ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (j : ι) :
    complexComplete a p a j = ↑(Real.sqrt (p j)) := by
  exact congrArg Complex.ofReal (complete_row a hp total j)

theorem complex_row_sq (a : ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (j : ι) :
    ‖complexComplete a p a j‖ ^ 2 = p j := by
  rw [complex_row a hp total,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp j)]

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_reflection_entry {v : Ω → ι → ℝ} (hv : ∀ i, Measurable fun t => v t i)
    (i j : ι) : Measurable fun t => reflection (v t) i j := by
  have he : Measurable fun t => energy (v t) :=
    Finset.measurable_sum _ fun k _ => (hv k).pow_const 2
  have hc : Measurable fun t => coeff (v t) := measurable_const.div he
  exact measurable_const.sub ((hc.mul (hv i)).mul (hv j))

theorem measurable_entry (a : ι) {p : Ω → ι → ℝ} (hp : ∀ i, Measurable fun t => p t i)
    (i j : ι) : Measurable fun t => complete a (p t) i j :=
  measurable_reflection_entry (v := fun t => axis a - roots (p t))
    (fun k => measurable_const.sub (Real.continuous_sqrt.measurable.comp (hp k))) i j

theorem measurable_complete (a : ι) {p : Ω → ι → ℝ} (hp : ∀ i, Measurable fun t => p t i) :
    @Measurable Ω (Matrix ι ι ℝ) _ (borel _) (fun t => complete a (p t)) := by
  change @Measurable Ω (ι → ι → ℝ) _ (borel _) _
  rw [← BorelSpace.measurable_eq]
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    measurable_entry a hp i j

theorem measurable_complex (a : ι) {p : Ω → ι → ℝ} (hp : ∀ i, Measurable fun t => p t i) :
    @Measurable Ω (Matrix ι ι ℂ) _ (borel _) (fun t => complexComplete a (p t)) := by
  change @Measurable Ω (ι → ι → ℂ) _ (borel _) _
  rw [← BorelSpace.measurable_eq]
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    Complex.continuous_ofReal.measurable.comp (measurable_entry a hp i j)


def realSection (a : ι) (p : ι → ℝ) : Matrix.orthogonalGroup ι ℝ :=
  ⟨complete a p, complete_orthogonal a p⟩

def complexSection (a : ι) (p : ι → ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨complexComplete a p, complex_unitary a p⟩

theorem measurable_realSection (a : ι) {p : Ω → ι → ℝ}
    (hp : ∀ i, Measurable fun t => p t i) :
    @Measurable Ω (Matrix.orthogonalGroup ι ℝ) _ (borel _) (fun t => realSection a (p t)) := by
  change @Measurable Ω _ _ (@borel _ (TopologicalSpace.induced
    (fun U : Matrix.orthogonalGroup ι ℝ => (U.val : Matrix ι ι ℝ)) _)) _
  rw [borel_comap]
  rintro _ ⟨s,hs,rfl⟩
  exact measurable_complete a hp hs

theorem measurable_complexSection (a : ι) {p : Ω → ι → ℝ}
    (hp : ∀ i, Measurable fun t => p t i) :
    @Measurable Ω (Matrix.unitaryGroup ι ℂ) _ (borel _) (fun t => complexSection a (p t)) := by
  change @Measurable Ω _ _ (@borel _ (TopologicalSpace.induced
    (fun U : Matrix.unitaryGroup ι ℂ => (U.val : Matrix ι ι ℂ)) _)) _
  rw [borel_comap]
  rintro _ ⟨s,hs,rfl⟩
  exact measurable_complex a hp hs

end Measurability

section Padding
variable {κ : Type*}

/-- Zero extension along any choice of distinct slots. -/
def pad (e : κ ↪ ι) (p : κ → ℝ) := Function.extend e p (fun _ => 0)

omit [Fintype ι] [DecidableEq ι] in
lemma pad_slot (e : κ ↪ ι) (p : κ → ℝ) (k : κ) : pad e p (e k) = p k :=
  e.injective.extend_apply _ _ _

omit [Fintype ι] [DecidableEq ι] in
lemma pad_outside (e : κ ↪ ι) (p : κ → ℝ) (j : ι) (hj : j ∉ Set.range e) :
    pad e p j = 0 := Function.extend_apply' _ _ _ hj

omit [Fintype ι] [DecidableEq ι] in
lemma pad_nonneg (e : κ ↪ ι) {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (i : ι) :
    0 ≤ pad e p i := by
  by_cases h : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    rw [pad_slot]
    exact hp k
  rw [pad_outside e p i h]

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_pad {Ω : Type*} [MeasurableSpace Ω] (e : κ ↪ ι)
    {p : Ω → κ → ℝ} (hp : ∀ k, Measurable fun t => p t k) (i : ι) :
    Measurable fun t => pad e (p t) i := by
  by_cases h : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    simp only [pad_slot]
    exact hp k
  simp only [pad_outside e _ i h]
  exact measurable_const

variable [Fintype κ]

lemma pad_sum (e : κ ↪ ι) (p : κ → ℝ) : ∑ i, pad e p i = ∑ k, p k := by
  calc
    _ = ∑ i ∈ univ.image e, pad e p i := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      exact pad_outside _ _ _ (by
        rintro ⟨k,rfl⟩
        exact hi (mem_image_of_mem e (mem_univ _)))
    _ = _ := by
      rw [sum_image e.injective.injOn]
      simp only [pad_slot]

theorem padded_rows (a : ι) (e : κ ↪ ι) {p : κ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (total : ∑ k, p k = 1) (i : ι) :
    complete a (pad e p) a i = Real.sqrt (pad e p i) ∧
    ‖complexComplete a (pad e p) a i‖ ^ 2 = pad e p i := by
  have h := (pad_sum e p).trans total
  exact ⟨complete_row a (pad_nonneg e hp) h i, complex_row_sq a (pad_nonneg e hp) h i⟩

end Padding


/-- A list shorter than the ambient dimension occupies the initial slots. -/
def listWeights {d : ℕ} (p : List ℝ) (h : p.length ≤ d) : Fin d → ℝ :=
  pad (Fin.castLEEmb h) p.get

theorem list_completion {d : ℕ} (a : Fin d) (p : List ℝ) (h : p.length ≤ d)
    (hp : ∀ t ∈ p, 0 ≤ t) (total : p.sum = 1) :
    let w := listWeights p h
    complete a w ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
    complexComplete a w ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
    (∀ k : Fin p.length, complete a w a (Fin.castLEEmb h k) = Real.sqrt (p.get k)) ∧
    (∀ j : Fin d, p.length ≤ j.val → complete a w a j = 0) ∧
    (∀ j : Fin d, ‖complexComplete a w a j‖ ^ 2 = w j) := by
  have hn (k : Fin p.length) : 0 ≤ p.get k := hp _ (List.get_mem p k)
  have ht : ∑ k, p.get k = 1 := by
    rw [← Fin.sum_ofFn, List.ofFn_get, total]
  have rows := padded_rows a (Fin.castLEEmb h) hn ht
  refine ⟨complete_orthogonal _ _, complex_unitary _ _, ?_, ?_, fun j => (rows j).2⟩
  · intro k
    exact (rows _).1.trans (congrArg Real.sqrt (pad_slot _ _ k))
  · intro j hj
    have out : j ∉ Set.range (Fin.castLEEmb h) := by
      rintro ⟨k,rfl⟩
      exact (Nat.not_le_of_lt k.isLt) hj
    exact (rows j).1.trans (by rw [pad_outside _ _ _ out, Real.sqrt_zero])

/-- Left multiplication by a unitary fixing the coordinate axis preserves
the prescribed row, with the same transformation on every column. -/
theorem stabilizer_row {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (a : ι) {U : Matrix ι ι 𝕜} (hu : U ∈ Matrix.unitaryGroup ι 𝕜)
    (fix : ∀ i, U i a = (1 : Matrix ι ι 𝕜) i a)
    (M : Matrix ι ι 𝕜) (j : ι) : (U * M) a j = M a j := by
  have row (k : ι) : U a k = (1 : Matrix ι ι 𝕜) a k := by
    have h := congrArg (fun N : Matrix ι ι 𝕜 => N a k)
      (Matrix.mem_unitaryGroup_iff'.mp hu)
    change (star U * U) a k = _ at h
    have he (i : ι) : star U a i = if i = a then 1 else 0 := by
      rw [Matrix.star_apply, fix, Matrix.one_apply]
      split <;> simp
    simpa [Matrix.mul_apply, he, Matrix.one_apply] using h
  simp [Matrix.mul_apply, row, Matrix.one_apply]

end ProjectiveMomentLifting.Completion
