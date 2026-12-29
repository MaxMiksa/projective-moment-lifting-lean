import ProjectiveMomentLifting.OrbitTable49
import ProjectiveMomentLifting.OrbitTable76
import ProjectiveMomentLifting.OrbitTableCover

namespace ProjectiveMomentLifting.Orbit

theorem arithmetic49 : Arithmetic c49 where
  valid := valid49
  covered := covered49
  large := by decide +kernel
  prime := prime49
  parity := by decide +kernel
  euler := by decide +kernel
  small := by decide +kernel

theorem arithmetic76 : Arithmetic c76 where
  valid := valid76
  covered := covered76
  large := by decide +kernel
  prime := prime76
  parity := by decide +kernel
  euler := by decide +kernel
  small := by decide +kernel

theorem Arithmetic.denominator {F : Type*} [Field F] {c : Params} [CharP F c.p]
    {z : F} (h : Arithmetic c) (hz : Chain c z) : 2+3*z ≠ 0 := by
  obtain ⟨a,⟨i,hi,rfl⟩,rfl⟩ := hz
  obtain ⟨w,hw⟩ := h.covered i (Nat.zero_le _) hi
  simp only [row,Bool.and_eq_true] at hw
  have hr := hw.1.2
  simp only [rootsOK,Bool.and_eq_true,beq_iff_eq] at hr
  have he := congrArg (Nat.cast : Nat → F) hr.1.1.1.1.1.1
  rw [← CharP.cast_eq_mod F c.p] at he
  push_cast at he
  exact left_ne_zero_of_mul_eq_one he

end ProjectiveMomentLifting.Orbit
