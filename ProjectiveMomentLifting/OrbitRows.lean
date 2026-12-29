import ProjectiveMomentLifting.OrbitForm
import ProjectiveMomentLifting.ExpansionTail
import ProjectiveMomentLifting.CyclicTail

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000

structure Planar (B : Fin 12 → Columns) : Prop where
  orth : ∀ i, Orthonormal ℝ (B i)
  third : ∀ i, B i 2 = B 0 2
  transfer : ∀ i k, 2 ≤ k → k ≤ 32 → orbitTransfer (B i) B k i = multiplier k

variable {P : ℕ → ℝ → ℝ} {B : Fin 12 → Columns} {f : Space → ℝ} {C : ℝ}
    {x z : Space} {k j : ℕ}

theorem test_good (B : Fin 12 → Columns) (hf : Measurable f) (hc : ∀ y, |f y| ≤ C) :
    Good (orbitSum B f) := by
  intro i
  simp only [orbitSum,columnSum]
  apply integrable_finset_sum
  intro j _
  exact (integrable_const C).mono'
    (hf.comp (eval_cont (𝕜 := ℝ) (B i j)).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => hc _)

theorem test_bound (hB : Planar B)
    (hr : ∀ v : Fin 3 → Space, Orthonormal ℝ v → |∑ i, f (v i)| ≤ 1)
    (U : Rot) (i : Fin 12) : |orbitSum B f U i| ≤ 1 := by
  apply hr (fun j => U.val (B i j))
  exact ⟨fun j => (unitary.norm_map U _).trans ((hB.orth i).1 j),
    fun _ _ h => (unitary.inner_map_map U _ _).trans ((hB.orth i).2 h)⟩

theorem read_const {F : Rot → Samples} {hf : Good F} {W : Wave} {v : ℝ}
    (he : ∀ i, (∫ U, F U i * operator (W U) i ∂uniform Rot) = v) :
    readout F hf W = v := by
  change (∑ i, ∫ U, F U i * operator (W U) i ∂uniform Rot)/12 = v
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  <;> ring

def row (B : Fin 12 → Columns) (x : Space) (k : ℕ) : Wave :=
  ⟨orbitSum B (harmonic x k),continuous_pi fun i =>
    continuous_finset_sum Finset.univ fun j _ => (harmonic_cont x k).comp (eval_cont (𝕜 := ℝ) (B i j))⟩

theorem row_count (hf : Measurable f) (hc : ∀ y, |f y| ≤ C) (hB : Planar B)
    (hx : ‖x‖ = 1) (hk : 2 ≤ k) (hu : k ≤ 32) :
    readout (orbitSum B f) (test_good B hf hc) (row B x k) =
      multiplier k * ∫ y, f y * harmonic x k y ∂sphere ℝ x := by
  apply read_const
  intro i
  rw [← hB.transfer i k hk hu]
  exact rotated_counting (B i) B (hB.orth i).1 (fun j => (hB.orth j).1) hx hk hu hf hc i

theorem row_pair (hB : Planar B) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hk : 2 ≤ k) (hu : k ≤ 32) (hj : j ≤ 32) :
    gramForm (row B x j) (row B z k) = multiplier k *
      (if j = k then zonal k (height ℝ z x)/(4*(k:ℝ)+1) else 0) := by
  change readout _ (good_cont _) _ = _
  apply read_const
  intro i
  rw [← hB.transfer i k hk hu]
  exact rotated_correlation (B i) B (hB.orth i).1 (fun r => (hB.orth r).1) hx hz hk hu hj i

theorem mult_ne (hk : 2 ≤ k) (hu : k ≤ 32) : multiplier k ≠ 0 := by
  have h : 0 < (multiplierNum k:ℝ) := Int.cast_pos.mpr (mode_correct hk hu).1
  exact (div_pos h (by positivity : (0:ℝ) < 1000 * 4^(2*k))).ne'

def headWave (P : ℕ → ℝ → ℝ) (B : Fin 12 → Columns) (x : Space) : Wave :=
  ∑ k ∈ Finset.Icc 2 32, (Expansion.coeff P k / multiplier k) • row B x k

theorem head_count (hf : Measurable f) (hc : ∀ y, |f y| ≤ C) (hB : Planar B)
    (h : Expansion.Family P) (hx : ‖x‖ = 1) :
    readout (orbitSum B f) (test_good B hf hc) (headWave P B x) =
      ∑ k ∈ Finset.Icc 2 32, Expansion.coeff P k *
        ∫ y, f y * P k (height ℝ x y) ∂sphere ℝ x := by
  rw [headWave,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  rw [map_smul,smul_eq_mul,row_count hf hc hB hx hl hu,← mul_assoc,
    div_mul_cancel₀ _ (mult_ne hl hu),h.low k hl hu]
  rfl

end ProjectiveMomentLifting.Cyclic
