import ProjectiveMomentLifting.OrthoRows
import ProjectiveMomentLifting.OrthoLaw

/-! Positive projector measures for a mixture of frames with a prescribed column. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoLaw
open MeasureTheory Quotient OrthoRows

variable {K : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K] {d : ℕ}
variable (β : Measure (Frames K d)) [IsProbabilityMeasure β]

/-- Unnormalized distribution of the columns other than the marked one. -/
def otherCols (j : Fin d) : Measure (Square K d) :=
  ∑ i ∈ Finset.univ.erase j, β.map (col i)

def main (j : Fin d) (a : ℝ) : Measure (Square K d) :=
  ENNReal.ofReal (q d a / d) • (∑ i, Measure.dirac (P (w K d a i))) +
  ENNReal.ofReal ((1-a^2) / d) • otherCols β j

def neg (K : Type*) [RCLike K] [MeasurableSpace K] (d : ℕ) : Measure (Square K d) :=
  ENNReal.ofReal (1 / (d : ℝ)) • (∑ i, Measure.dirac (P (e K d i)))

def rem (j : Fin d) (a : ℝ) : Measure (Square K d) :=
  ENNReal.ofReal (q d a / d) • (∑ i, Measure.dirac (P (t K d i))) +
  ENNReal.ofReal ((1-a^2) / d) • otherCols β j

def opp (K : Type*) [RCLike K] [MeasurableSpace K] (d : ℕ) (a : ℝ) :
    Measure (Square K d) :=
  ENNReal.ofReal (q d a / d) • (∑ i, Measure.dirac (P (v K d a i))) +
  ENNReal.ofReal (1-q d a) • neg K d

local instance finiteScale {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (r : ℝ) : IsFiniteMeasure (ENNReal.ofReal r • μ) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

instance (j : Fin d) : IsFiniteMeasure (otherCols β j) := by
  unfold otherCols
  infer_instance

instance (j : Fin d) (a : ℝ) : IsFiniteMeasure (main β j a) := by
  unfold main
  infer_instance

instance : IsFiniteMeasure (neg K d) := by
  unfold neg
  infer_instance

instance (j : Fin d) (a : ℝ) : IsFiniteMeasure (rem β j a) := by
  unfold rem
  infer_instance

instance (a : ℝ) : IsFiniteMeasure (opp K d a) := by
  unfold opp
  infer_instance

private theorem boundedInt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {F : X → ℝ} (hm : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    Integrable F μ := by
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards with x
  exact (Real.norm_eq_abs _).trans_le (hb x)

omit [BorelSpace K] in
private theorem atomsInt (M : Square K d) {F : Square K d → ℝ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    (∫ x, F x ∂∑ i, Measure.dirac (P (M i))) = ∑ i, F (P (M i)) := by
  rw [integral_finset_sum_measure (fun i _ => boundedInt (Measure.dirac (P (M i))) hm hb)]
  simp_rw [fun x => integral_dirac' F x hm.stronglyMeasurable]

theorem colMeasurable (i : Fin d) : Measurable (col (K := K) i) :=
  continuous_P.measurable.comp ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem integral_otherCols (j : Fin d) (hflat : ∀ᵐ y ∂β, y.val j = s K d)
    {F : Square K d → ℝ} (hm : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    (∫ x, F x ∂otherCols β j) =
      (∫ y, ∑ i, F (col i y) ∂β) - F (P (s K d)) := by
  have hi (i : Fin d) : Integrable (fun y => F (col i y)) β :=
    boundedInt β (hm.comp (colMeasurable i)) (fun y => hb _)
  have hfirst : (∫ y, F (col j y) ∂β) = F (P (s K d)) := by
    trans ∫ _y, F (P (s K d)) ∂β
    · apply integral_congr_ae
      filter_upwards [hflat] with y hy
      rw [col,hy]
    · simp
  have he (i : Fin d) : (∫ x, F x ∂β.map (col i)) = ∫ y, F (col i y) ∂β :=
    integral_map (colMeasurable i).aemeasurable hm.aestronglyMeasurable
  rw [otherCols,integral_finset_sum_measure (fun i _ => boundedInt (β.map (col i)) hm hb),
    integral_finset_sum _ (fun i _ => hi i)]
  simp_rw [he]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),hfirst]

private theorem evalPair {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    {F : X → ℝ} (hm : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    (∫ x, F x ∂(ENNReal.ofReal r • μ + ENNReal.ofReal u • ν)) =
      r * (∫ x, F x ∂μ) + u * (∫ x, F x ∂ν) := by
  rw [integral_add_measure (boundedInt (ENNReal.ofReal r • μ) hm hb)
      (boundedInt (ENNReal.ofReal u • ν) hm hb),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal hu,smul_eq_mul,smul_eq_mul]

private theorem weightNonneg (hd : 3 ≤ d) (a : ℝ) : 0 ≤ q d a / d :=
  div_nonneg (q_pos hd a).le (Nat.cast_nonneg _)

private theorem tailNonneg {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ (1-a^2) / d :=
  div_nonneg (by nlinarith) (Nat.cast_nonneg _)

theorem integral_main (j : Fin d) (hflat : ∀ᵐ y ∂β, y.val j = s K d)
    (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {F : Square K d → ℝ} (hm : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    (∫ x, F x ∂main β j a) =
      q d a/d * (∑ i, F (P (w K d a i))) +
      (1-a^2)/d * ((∫ y, ∑ i, F (col i y) ∂β) - F (P (s K d))) := by
  rw [main,evalPair _ _ (weightNonneg hd a) (tailNonneg ha ha1) hm hb,
    atomsInt _ hm hb,integral_otherCols β j hflat hm hb]

omit [BorelSpace K] in
theorem integral_neg {F : Square K d → ℝ} (hm : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    (∫ x, F x ∂neg K d) =
      1/d * (∑ i, F (P (e K d i))) := by
  rw [neg,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    atomsInt _ hm hb]

theorem integral_rem (j : Fin d) (hflat : ∀ᵐ y ∂β, y.val j = s K d)
    (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {F : Square K d → ℝ} (hm : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    (∫ x, F x ∂rem β j a) =
      q d a/d * (∑ i, F (P (t K d i))) +
      (1-a^2)/d * ((∫ y, ∑ i, F (col i y) ∂β) - F (P (s K d))) := by
  rw [rem,evalPair _ _ (weightNonneg hd a) (tailNonneg ha ha1) hm hb,
    atomsInt _ hm hb,integral_otherCols β j hflat hm hb]

omit [BorelSpace K] in
theorem integral_opp (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {F : Square K d → ℝ} (hm : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    (∫ x, F x ∂opp K d a) =
      q d a/d * (∑ i, F (P (v K d a i))) +
      (1-q d a) * (1/d * (∑ i, F (P (e K d i)))) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hq : 0 ≤ 1 - q d a := by
    unfold q
    linarith [div_le_self (show 0 ≤ 1-a^2 by nlinarith) hd']
  rw [opp,evalPair _ _ (weightNonneg hd a) hq hm hb,atomsInt _ hm hb,integral_neg hm hb]

end ProjectiveMomentLifting.OrthoLaw
