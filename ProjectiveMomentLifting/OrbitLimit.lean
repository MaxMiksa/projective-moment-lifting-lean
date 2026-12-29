import ProjectiveMomentLifting.OrbitRecovery
import ProjectiveMomentLifting.OrbitCombine
import ProjectiveMomentLifting.DuoCancel
import ProjectiveMomentLifting.CouplingQuotient
import ProjectiveMomentLifting.AxisPolyFunk
import ProjectiveMomentLifting.AxisPolySpan

/-! Only the finite band uses the rotating columns. All higher degrees
are recovered from the common last column. The common-column correction
is orthogonal to the entire finite band, also for different axes. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000
variable {P : ℕ → ℝ → ℝ} {B : Fin 12 → Columns} {f : Space → ℝ} {C : ℝ}
    {x z : Space} {k j : ℕ}

open Filter Topology Quotient
variable {ι : Type*} [Fintype ι] (a b : Law ι) (v : ι → Vec ℝ 3)

theorem full_energy (hv : ∀ i, UnitVec (v i)) (he : EqualMoment a b v)
    (hB : Planar B) (h : Expansion.Family P) (hs : Spectral P) (N : ℕ) :
    let x := fun i => Sampling.vector (v i)
    let W := mixWave a b (fun i => headWave P B (x i) + dcSum h B (x i) N)
    gramForm W W ≤ 38885/1000000 := by
  intro x W
  have hx (i) : ‖x i‖ = 1 := Sampling.vector_unit (hv i)
  let u (i) := headWave P B (x i)
  let w (i) := dcSum h B (x i) N
  have e : W = mixWave a b u + mixWave a b w := by
    unfold W mixWave u w
    simp only [smul_add,Finset.sum_add_distrib]
  have hp : (fun i j => gramForm (u i) (u j)) = kernel v := by
    funext i j
    unfold u
    rw [head_pair hB h (hx i) (hx j)]
    unfold x
    rw [Duo.projected_height,gram]
    rfl
  have hz : gramForm (mixWave a b u) (mixWave a b w) = 0 := by
    rw [combined]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [show gramForm (u i) (w j) = 0 from zero_cross hB h hs (hx j) (hx i) N,mul_zero]
  have ht (i) : gramForm (w i) (w i) ≤ 25/16 * residual := energy_dc hB h (hx i) N
  have hn : 0 ≤ 25/16 * residual := by
    have hr := Expansion.tail h 0
    norm_num at hr
    positivity
  rw [e]
  simp only [map_add,LinearMap.add_apply]
  rw [hz,gram_symm (mixWave a b w) (mixWave a b u),
    hz,zero_add,add_zero,combined_self]
  dsimp only
  rw [hp]
  exact (add_le_add le_rfl (combined_bound a b w hn ht)).trans (uniform_ceiling a b v hv he)

set_option maxRecDepth 4096 in
theorem spectral_price (hv : ∀ i, UnitVec (v i)) (he : EqualMoment a b v)
    (hB : Planar B) (h : Expansion.Family P) (hs : Spectral P)
    (hf : Measurable f) (hc : ∀ y, |f y| ≤ C)
    (hr : ∀ v : Fin 3 → Space, Orthonormal ℝ v → |∑ i, f (v i)| ≤ 1) :
    let x := fun i => Sampling.vector (v i)
    |∑ i, diff a b i * (∫ y, f y*density (Real.sqrt (height ℝ (x i) y)) ∂sphere ℝ (x i))| ≤
      Real.sqrt (38885/1000000) := by
  intro x
  let W (N : ℕ) (i : ι) := headWave P B (x i) + dcSum h B (x i) N
  let L := readout (orbitSum B f) (test_good B hf hc)
  have hlim := tendsto_finset_sum (Finset.univ : Finset ι) fun i _ =>
    (recovery hf hc hB h hs (Sampling.vector_unit (hv i))).const_mul (diff a b i)
  apply le_of_tendsto hlim.abs
  apply Eventually.of_forall
  intro N
  have h₁ : |L (mixWave a b (W N))| ≤ Real.sqrt (38885/1000000) :=
    (read_le (test_good B hf hc) (test_bound hB hr) (mixWave a b (W N))).trans
      (Real.sqrt_le_sqrt (show gramForm (mixWave a b (W N)) (mixWave a b (W N)) ≤
        38885/1000000 from full_energy a b v hv he hB h hs N))
  simp only [mixWave,map_sum,map_smul,smul_eq_mul] at h₁
  exact h₁

theorem rotation_bound (hB : Planar B) (h : Expansion.Family P) (hs : Spectral P) :
    Finite.Cquot ℝ 3 ≤ 3 + Real.sqrt (38885/1000000) := by
  apply Coupling.quotient
  intro f hf hb he hr ι inst a b v hv heq
  obtain ⟨C,hc⟩ := hb
  have h₁ := Duo.cancel hf he hc hr ι a b v hv heq
  have h₂ := spectral_price a b v hv heq hB h hs hf hc hr
  dsimp only [diff] at h₁ h₂
  simp only [mul_sub,Finset.sum_sub_distrib] at h₁
  exact (show ∀ u t : ℝ, |u-t| ≤ 3 → |t| ≤ Real.sqrt (38885/1000000) →
    |u| ≤ 3 + Real.sqrt (38885/1000000) from fun u t h₃ h₄ =>
      (sub_add_cancel u t ▸ (abs_add_le (u-t) t).trans (add_le_add h₃ h₄))) _ _ h₁ h₂

theorem polynomials : Expansion.Family AxisPoly.P where
  cont := AxisPoly.continuous_P
  orth j k := by simp only [AxisPoly.orthogonal,eq_comm]
  span := AxisPoly.power_mem
  zero := AxisPoly.P_zero
  one := AxisPoly.P_one
  low _ _ hu := funext (AxisPoly.P_eq hu)

theorem all_degrees : Spectral AxisPoly.P :=
  fun k _ _ _ _ hx hz hy ho => AxisPoly.funk hx hz hy ho k


end ProjectiveMomentLifting.Cyclic
