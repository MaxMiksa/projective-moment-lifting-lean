import ProjectiveMomentLifting.CyclicRotateWaves
import ProjectiveMomentLifting.CyclicTransfer

/-! The matrix of the twelve sample operator depends only on the cyclic lag. -/
noncomputable section
open Real
namespace ProjectiveMomentLifting.Cyclic
namespace Rotation

theorem lag (i j : Fin 12) :
    phase (j+i) - phase i = phase j ∨ phase (j+i) - phase i = phase j - 2*π := by
  have h : (j+i).val = j.val + i.val ∨ (j+i).val + 12 = j.val + i.val := by
    rw [Fin.val_add]
    omega
  unfold phase
  rcases h with h|h
  · left
    rw [h, Nat.cast_add]
    ring
  · right
    have e : ((j+i).val:ℝ) + 12 = j.val + (i.val:ℝ) := by exact_mod_cast h
    rw [show ((j+i).val:ℝ) = j.val + (i.val:ℝ) - 12 by linarith]
    ring

theorem cosine_lag (i j : Fin 12) :
    cos (phase (j+i) - phase i) = cos (phase j) := by
  rcases lag i j with h|h
  · rw [h]
  · rw [h, cos_sub_two_pi]

theorem second_lag (i j : Fin 12) :
    cos (2*phase (j+i) - 2*phase i) = cos (2*phase j) := by
  rw [← mul_sub, cos_two_mul, cosine_lag, cos_two_mul]

theorem entry_lag (i j : Fin 12) :
    value (rowWeight j.val) = 24000 * entry i (j+i) := by
  simp only [rowWeight, value_add, value_scalar, value_times, wave_one, wave_two,
    Int.cast_ofNat, entry, dc, (samples _).1, (samples _).2, (double_samples _).1,
    (double_samples _).2]
  have h := cosine_lag i j
  have g := second_lag i j
  rw [cos_sub] at h g
  linarith only [h, g]

end Rotation

end ProjectiveMomentLifting.Cyclic
