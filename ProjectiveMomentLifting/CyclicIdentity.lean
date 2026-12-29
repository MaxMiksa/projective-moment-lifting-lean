import ProjectiveMomentLifting.CyclicWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace ProjectiveMomentLifting.Cyclic

theorem ev_zero (p : List ℤ) : ev 0 p = (p.head?.getD 0 : ℤ) := by
  cases p <;> simp [ev]

theorem ev_one (p : List ℤ) : ev 1 p = (p.sum:ℝ) := by
  induction p with
  | nil => simp [ev]
  | cons c p ih => simp [ev, ih]

def term (k : ℕ) (t : ℝ) :=
  modeEnergy k / multiplier k *
    ((1-t)*zonal k 0 + t*zonal k 1 - zonal k t) / 2

theorem ev_chord {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 32) (t : ℝ) :
    (weight k:ℝ) * ev t (chord k) / ((scale:ℝ)*1000000000*factor) = term k t := by
  obtain ⟨_,_,hs,hh⟩ := mode_correct hk hk'
  rw [mul_div_right_comm, weight_spec hk hk']
  simp only [term, zonal, ev_zero, ev_one, hs, hh, Option.getD_some,
    chord, ev_combine, ev, Int.cast_one, Int.cast_neg, Int.cast_sub]
  ring

theorem ev_assembly (n : ℕ) (hn : n ≤ 31) (t : ℝ) :
    ev t (assemble n) / ((scale:ℝ)*1000000000*factor) =
      ∑ i ∈ Finset.range n, term (i+2) t := by
  induction n with
  | zero => simp [assemble, ev]
  | succ n ih =>
    rw [assemble, ev_combine, Int.cast_one, one_mul, add_div, ih (by omega),
      ev_chord (by omega) (by omega), Finset.sum_range_succ]

theorem spectral_identity (t : ℝ) :
    defect t = ∑ i ∈ Finset.range 31, term (i+2) t := by
  rw [← ev_assembly 31 le_rfl, exact_assembly, ev_scale, defect]
  have h := factor_pos.ne'
  rw [mul_comm (factor:ℝ), mul_div_mul_right _ _ h]

def residual : ℝ := (remainderNum:ℝ) / remainderDen

theorem residual_lt : residual < 49/1000000 := by
  have hp : 0 < remainderDen := by
    have c : 0 < common := Int.cast_pos.mp common_pos
    unfold remainderDen
    positivity
  rw [residual, div_lt_div_iff₀ (Int.cast_pos.mpr hp) (by norm_num)]
  exact_mod_cast residual_check.2

end ProjectiveMomentLifting.Cyclic
