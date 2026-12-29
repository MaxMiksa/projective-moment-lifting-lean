import ProjectiveMomentLifting.CyclicTransfer

/-! The twelve frames rotate in the first coordinate plane. -/
noncomputable section
open Real
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
open scoped RealInnerProductSpace
set_option maxHeartbeats 260000

def angle (i : Fin 12) : ℝ := (i.val : ℝ) * (π / 24)

def rotations (i : Fin 12) : Columns :=
  ![point (cos (angle i)) (sin (angle i)) 0,
    point (-sin (angle i)) (cos (angle i)) 0,
    point 0 0 1]

theorem rotations_pole (i : Fin 12) : rotations i 2 = point 0 0 1 := rfl

theorem rotations_third (i : Fin 12) : rotations i 2 = rotations 0 2 :=
  (rotations_pole i).trans (rotations_pole 0).symm

theorem rotations_unit (i : Fin 12) (j : Fin 3) : ‖rotations i j‖ = 1 := by
  apply (unit_point _).mpr
  fin_cases j
  · change cos (angle i)^2 + sin (angle i)^2 + (0:ℝ)^2 = 1
    rw [cos_sq_add_sin_sq]; norm_num
  · change (-sin (angle i))^2 + cos (angle i)^2 + (0:ℝ)^2 = 1
    rw [neg_sq, sin_sq_add_cos_sq]; norm_num
  · change (0:ℝ)^2 + 0^2 + 1^2 = 1
    norm_num

theorem rotations_orthonormal (i : Fin 12) : Orthonormal ℝ (rotations i) := by
  refine ⟨rotations_unit i, ?_⟩
  intro j l h
  rw [← dot_inner]
  fin_cases j <;> fin_cases l <;>
    simp [rotations,point,dot,unpack] at h ⊢ <;> ring

def overlapAngle (i j : Fin 12) := cos (angle j - angle i)^2

theorem plane_transfer (i j : Fin 12) (k : ℕ) :
    transfer (rotations i) (rotations j) k =
      zonal k 1 + 4*zonal k 0 +
      2*(zonal k (overlapAngle i j) + zonal k (1-overlapAngle i j)) := by
  have h (x y : Space) : height ℝ x y = (dot (unpack x) (unpack y))^2 := by
    rw [dot_inner, height, Real.norm_eq_abs, sq_abs]
  have e : 1 - overlapAngle i j = sin (angle j - angle i)^2 := by
    unfold overlapAngle
    linarith [sin_sq_add_cos_sq (angle j - angle i)]
  rw [e]
  simp [transfer, Fin.sum_univ_succ, h, rotations, point, dot, unpack, overlapAngle]
  simp only [cos_sub,sin_sub]
  ring

end ProjectiveMomentLifting.Cyclic
