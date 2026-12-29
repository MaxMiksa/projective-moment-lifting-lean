import ProjectiveMomentLifting.OrbitTail
import ProjectiveMomentLifting.ColumnAverage
import ProjectiveMomentLifting.ExpansionTest
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000
variable {P : ℕ → ℝ → ℝ} {B : Fin 12 → Columns} {f : Space → ℝ} {C : ℝ}
    {x z : Space} {k j : ℕ}

open Filter Topology

def Spectral (P : ℕ → ℝ → ℝ) := ∀ k, 33 ≤ k → Eigen (P k) (eigenvalue k)

theorem tail_count (hf : Measurable f) (hc : ∀ y, |f y| ≤ C) (hB : Planar B)
    (h : Expansion.Family P) (hs : Spectral P) (hx : ‖x‖ = 1) (N : ℕ) :
    readout (orbitSum B f) (test_good B hf hc) (dcSum h B x N) =
      ∑ k ∈ Finset.Icc 33 N, Expansion.coeff P k *
        ∫ y, f y * P k (height ℝ x y) ∂sphere ℝ x := by
  rw [dcSum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hl := (Finset.mem_Icc.mp hk).1
  have hn : factorDC k ≠ 0 := by linarith [factor_bound hl]
  rw [map_smul,smul_eq_mul]
  have e : readout (orbitSum B f) (test_good B hf hc) (dcRow h B x k) =
      factorDC k * (∫ y, f y * P k (height ℝ x y) ∂sphere ℝ x) :=
    dc_read _ h hB fun i => single_count (h.cont k) (hs k hl) (hB.orth i) hx hf (fun _ _ => hc _)
  rw [e,← mul_assoc,div_mul_cancel₀ _ hn]

theorem zero_pair (hB : Planar B) (h : Expansion.Family P) (hs : Spectral P)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hk : 2 ≤ k) (hu : k ≤ 32) (hj : 33 ≤ j) :
    gramForm (row B z k) (dcRow h B x j) = 0 := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    (((continuous_ev (leg k)).div_const ((4:ℝ)^k)).abs.continuousOn)
  apply dc_read (good_cont _) h hB
  intro i
  have hc (l : Fin 3) (U : Rot) : |harmonic z k (U.val (B i l))| ≤ D :=
    hD (mem_image_of_mem _ (height_mem (𝕜 := ℝ) hz
      ((unitary.norm_map U _).trans ((hB.orth i).1 l))))
  exact (single_count (h.cont j) (hs j hj) (hB.orth i) hx
    (harmonic_cont z k).measurable hc).trans
      (by rw [off_integral h hx hz hk hu hj,mul_zero])

theorem zero_cross (hB : Planar B) (h : Expansion.Family P) (hs : Spectral P)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (N : ℕ) :
    gramForm (headWave P B z) (dcSum h B x N) = 0 := by
  simp only [headWave,dcSum,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  rw [zero_pair hB h hs hx hz hl hu (Finset.mem_Icc.mp hj).1]
  ring

theorem energy_dc (hB : Planar B) (h : Expansion.Family P) (hx : ‖x‖ = 1) (N : ℕ) :
    gramForm (dcSum h B x N) (dcSum h B x N) ≤ 25/16 * residual :=
  dc_gram h hB hx (fun j k =>
    (radial_pair (h.cont j) (h.cont k) ((hB.orth 0).1 2) hx).trans (h.orth j k)) N

theorem recovery (hf : Measurable f) (hc : ∀ y, |f y| ≤ C) (hB : Planar B)
    (h : Expansion.Family P) (hs : Spectral P) (hx : ‖x‖ = 1) :
    Tendsto (fun N : ℕ => readout (orbitSum B f) (test_good B hf hc)
      (headWave P B x + dcSum h B x N)) atTop
      (𝓝 (∫ y, f y*density (Real.sqrt (height ℝ x y)) ∂sphere ℝ x)) := by
  refine (Expansion.test_limit h hx hf hc).congr' ?_
  filter_upwards [eventually_ge_atTop 32] with N hN
  rw [map_add,head_count hf hc hB h hx,tail_count hf hc hB h hs hx]
  have e : Finset.Icc 2 N = Finset.Icc 2 32 ∪ Finset.Icc 33 N := by
    ext i
    simp only [Finset.mem_union,Finset.mem_Icc]
    omega
  rw [e,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun i hi hi' => by
    simp only [Finset.mem_Icc] at hi hi'
    omega

end ProjectiveMomentLifting.Cyclic
