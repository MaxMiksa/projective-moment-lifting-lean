import ProjectiveMomentLifting.CyclicSpectrum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ProjectiveMomentLifting.Cyclic
noncomputable section

def correct (k : ℕ) : Bool :=
  decide (0 < multiplierNum k ∧ weight k * weightDen k = weightNum k ∧
    (leg k).sum = 4^k ∧ (leg k).head? = some ((-1:ℤ)^k * central k))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem all_correct : (List.range 31).all (fun i => correct (i+2)) = true := by
  decide +kernel

theorem mode_correct {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 32) :
    0 < multiplierNum k ∧ weight k * weightDen k = weightNum k ∧
    (leg k).sum = 4^k ∧ (leg k).head? = some ((-1:ℤ)^k * central k) := by
  have h := List.all_eq_true.mp all_correct (k-2) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hk, correct, decide_eq_true_eq] at h
  exact h

def modeEnergy (k : ℕ) : ℝ := (energyNum k:ℝ) / ((50*common:ℝ)^2 * 4^(2*k))
def multiplier (k : ℕ) : ℝ := (multiplierNum k:ℝ) / (1000 * 4^(2*k))
def zonal (k : ℕ) (t : ℝ) := ev t (leg k) / 4^k

theorem common_pos : 0 < (common:ℝ) := Int.cast_pos.mpr (by decide +kernel)
theorem factor_pos : 0 < (factor:ℝ) := Int.cast_pos.mpr (by decide +kernel)

theorem weight_spec {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 32) :
    (weight k:ℝ) / ((scale:ℝ)*1000000000*factor) =
      modeEnergy k / multiplier k / (2 * 4^k) := by
  obtain ⟨hp,he,_⟩ := mode_correct hk hk'
  have m : 0 < (multiplierNum k:ℝ) := Int.cast_pos.mpr hp
  have h := congrArg (fun z : ℤ => (z:ℝ)) he
  dsimp only at h
  unfold weightDen weightNum at h
  push_cast at h
  have c := common_pos
  have f := factor_pos
  have s := scale_pos
  unfold modeEnergy multiplier
  field_simp
  linarith only [congrArg (fun r : ℝ => r * 4^(2*k)) h]

end

end ProjectiveMomentLifting.Cyclic
