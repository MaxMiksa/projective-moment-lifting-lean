import ProjectiveMomentLifting.CyclicRotateGeometry
import ProjectiveMomentLifting.CyclicRotatePeriod

/-! Identification of the frame multiplier at each of the twelve starting frames. -/
noncomputable section
open Real
namespace ProjectiveMomentLifting.Cyclic
open Rotation

theorem rotation_gap (i j : Fin 12) :
    value (gap j.val) = 16*overlapAngle i (j+i)*(1-overlapAngle i (j+i)) := by
  have e : phase (j+i) - phase i = 2*(2*(angle (j+i) - angle i)) := by
    unfold phase angle
    ring
  have h := cosine_lag i j
  rw [e, cos_two_mul, cos_two_mul] at h
  rw [gap, value_add, value_scalar, value_times, wave_one, (samples j).1, ← h,
    overlapAngle]
  push_cast
  ring

theorem rotation_frame (i j : Fin 12) (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 32) :
    value (frame k j.val) =
      16^(k+1)*4^k * transfer (rotations i) (rotations (j+i)) k := by
  rw [plane_transfer, frame_spec j.val hk hu (rotation_gap i j)]

theorem rotations_transfer (i : Fin 12) (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 32) :
    orbitTransfer (rotations i) rotations k i = multiplier k := by
  let f := fun j => entry i j * transfer (rotations i) (rotations j) k
  have h : (∑ j : Fin 12, f (j+i)) = ∑ j : Fin 12, f j :=
    Equiv.sum_comp (Equiv.addRight i) f
  change (∑ j, f j) = _
  rw [← h]
  apply mul_left_cancel₀ (show (24000:ℝ)*(16^(k+1)*4^k) ≠ 0 by positivity)
  rw [← normalized_row hk hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [entry_lag i j, rotation_frame i j k hk hu]
  unfold f
  ring

end ProjectiveMomentLifting.Cyclic
