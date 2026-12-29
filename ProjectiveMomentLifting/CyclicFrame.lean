import ProjectiveMomentLifting.CyclicCross

noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 1800000
variable {x w z : Space}

abbrev Columns := Fin 3 → Space

def columnSum (A : Columns) (f : Space → ℝ) (U : Rot) := ∑ i, f (U.val (A i))

def transfer (A B : Columns) (k : ℕ) :=
  ∑ i, ∑ j, zonal k (height ℝ (B j) (A i))

theorem pair_columns (A B : Columns) {f g : Space → ℝ} (hf : Measurable f)
    {C : ℝ} (hc : ∀ i (U : Rot), |f (U.val (A i))| ≤ C) (hg : Continuous g) :
    (∫ U : Rot, columnSum A f U * columnSum B g U ∂uniform Rot) =
      ∑ i, ∑ j, pair (A i) (B j) f g := by
  have hi (i j : Fin 3) : Integrable
      (fun U : Rot => f (U.val (A i)) * g (U.val (B j))) (uniform Rot) := by
    have h := compactInt (μ := uniform Rot) (hg.comp (eval_cont (𝕜 := ℝ) (B j)))
    apply (h.norm.const_mul C).mono'
    · exact ((hf.comp (eval_cont (𝕜 := ℝ) (A i)).measurable).mul
        (hg.comp (eval_cont (𝕜 := ℝ) (B j))).measurable).aestronglyMeasurable
    · filter_upwards with U
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc i U) (norm_nonneg _)
  simp only [columnSum, Finset.sum_mul, pair]
  simp only [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finset_sum _ (fun j _ => hi i j)

theorem column_action (A B : Columns) (ha : ∀ i, ‖A i‖ = 1) (hb : ∀ j, ‖B j‖ = 1)
    (hx : ‖x‖ = 1) {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32)
    {f : Space → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ y, |f y| ≤ C) :
    (∫ U : Rot, columnSum A f U * columnSum B (harmonic x k) U ∂uniform Rot) =
      transfer A B k * ∫ y, f y * harmonic x k y ∂sphere ℝ x := by
  rw [pair_columns A B hf (fun _ _ => hc _) (harmonic_cont _ _)]
  simp only [transfer, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [harmonic_action (ha i) (hb j) hx hk hu hf (fun _ => hc _),
    independent (𝕜 := ℝ) (hx.trans (ha i).symm)]

theorem column_correlation (A B : Columns) (ha : ∀ i, ‖A i‖ = 1)
    (hb : ∀ j, ‖B j‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    {k j : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32) (hj : j ≤ 32) :
    (∫ U : Rot, columnSum A (harmonic x j) U * columnSum B (harmonic z k) U ∂uniform Rot) =
      transfer A B k * (if j = k then zonal k (height ℝ z x)/(4*(k:ℝ)+1) else 0) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    (((continuous_ev (leg j)).div_const ((4:ℝ)^j)).abs.continuousOn)
  have h (i : Fin 3) (U : Rot) : |harmonic x j (U.val (A i))| ≤ C :=
    hC (mem_image_of_mem _ (height_mem (𝕜 := ℝ) hx ((unitary.norm_map U (A i)).trans (ha i))))
  rw [pair_columns A B (harmonic_cont _ _).measurable h (harmonic_cont _ _)]
  simp only [transfer, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
    mixed_pair (ha i) (hb r) hx hz hk hu hj

end ProjectiveMomentLifting.Cyclic
