import ProjectiveMomentLifting.CyclicFrame
import ProjectiveMomentLifting.CyclicIntegral

noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 480000
variable {x w z : Space}

def entry (i j : Fin 12) : ℝ :=
  (2000 * (dc i * dc j) +
    1193 * (cosOne i * cosOne j + sinOne i * sinOne j) +
    880 * (cosTwo i * cosTwo j + sinTwo i * sinTwo j)) / 24000

theorem matrix_action (s : Samples) (i : Fin 12) :
    operator s i = ∑ j, entry i j * s j := by
  simp only [operator, coeff, entry, Finset.mul_sum, ← Finset.sum_add_distrib,
    div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

def orbitSum (B : Fin 12 → Columns) (g : Space → ℝ) (U : Rot) : Samples :=
  fun j => columnSum (B j) g U

def orbitTransfer (A : Columns) (B : Fin 12 → Columns) (k : ℕ) (i : Fin 12) :=
  ∑ j, entry i j * transfer A (B j) k

theorem operate_integral (B : Fin 12 → Columns) (i : Fin 12) (f : Rot → ℝ)
    (g : Space → ℝ) (hf : Integrable f (uniform Rot)) (hg : Continuous g) :
    (∫ U : Rot, f U * operator (orbitSum B g U) i ∂uniform Rot) =
      ∑ j, entry i j * ∫ U : Rot, f U * columnSum (B j) g U ∂uniform Rot := by
  have e (U : Rot) : f U * operator (orbitSum B g U) i =
      ∑ j, entry i j * (f U * columnSum (B j) g U) := by
    rw [matrix_action, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hi (j : Fin 12) : Integrable
      (fun U => entry i j * (f U * columnSum (B j) g U)) (uniform Rot) := by
    have h : Continuous (columnSum (B j) g) :=
      continuous_finset_sum _ fun r _ => hg.comp (eval_cont (𝕜 := ℝ) _)
    obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image h.norm.continuousOn
    have hb : ∀ᵐ U ∂uniform Rot, ‖columnSum (B j) g U‖ ≤ C :=
      Filter.Eventually.of_forall fun U => hC (mem_image_of_mem _ (mem_univ U))
    have hh : Integrable (fun U => f U * columnSum (B j) g U) (uniform Rot) := by
      refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
      filter_upwards [hb] with U hU
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hU (norm_nonneg _)
    exact hh.const_mul (entry i j)
  simp_rw [e]
  rw [integral_finset_sum _ (fun j _ => hi j)]
  simp only [integral_const_mul]

theorem rotated_counting (A : Columns) (B : Fin 12 → Columns)
    (ha : ∀ i, ‖A i‖ = 1) (hb : ∀ r j, ‖B r j‖ = 1)
    (hx : ‖x‖ = 1) {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32)
    {f : Space → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ y, |f y| ≤ C) (i : Fin 12) :
    (∫ U : Rot, columnSum A f U * operator (orbitSum B (harmonic x k) U) i ∂uniform Rot) =
      orbitTransfer A B k i * ∫ y, f y * harmonic x k y ∂sphere ℝ x := by
  have hi : Integrable (columnSum A f) (uniform Rot) := by
    apply integrable_finset_sum
    intro j _
    exact (integrable_const C).mono'
      (hf.comp (eval_cont (𝕜 := ℝ) (A j)).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => hc _)
  rw [operate_integral B i _ _ hi (harmonic_cont _ _), orbitTransfer, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [column_action A (B j) ha (hb j) hx hk hu hf hc, mul_assoc]

theorem rotated_correlation (A : Columns) (B : Fin 12 → Columns)
    (ha : ∀ i, ‖A i‖ = 1) (hb : ∀ r j, ‖B r j‖ = 1)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    {k j : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32) (hj : j ≤ 32) (i : Fin 12) :
    (∫ U : Rot, columnSum A (harmonic x j) U * operator (orbitSum B (harmonic z k) U) i
      ∂uniform Rot) =
      orbitTransfer A B k i * (if j = k then zonal k (height ℝ z x)/(4*(k:ℝ)+1) else 0) := by
  have hi : Continuous (columnSum A (harmonic x j)) :=
    continuous_finset_sum _ fun r _ => (harmonic_cont x j).comp (eval_cont (𝕜 := ℝ) _)
  rw [operate_integral B i _ _ (compactInt hi) (harmonic_cont _ _), orbitTransfer, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [column_correlation A (B r) ha (hb r) hx hz hk hu hj, mul_assoc]

end ProjectiveMomentLifting.Cyclic
