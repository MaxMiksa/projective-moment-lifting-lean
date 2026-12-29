import ProjectiveMomentLifting.CyclicRadial

noncomputable section
namespace ProjectiveMomentLifting.Cyclic

def slots (t : ℝ) :=
  let u := t*(1-t)
  1 + 2/25*u - 119/50*u^2 + 231/25*u^3

theorem slots_symm (t : ℝ) : slots (1-t) = slots t := by
  unfold slots
  ring

theorem slots_pos {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : 0 < slots t := by
  let u := t*(1-t)
  have hp : 0 ≤ u := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  have hu : u ≤ 1/4 := by unfold u; nlinarith [sq_nonneg (t-1/2)]
  change 0 < 1 + 2/25*u - 119/50*u^2 + 231/25*u^3
  nlinarith [pow_nonneg hp 3]

theorem radial_identity (r : ℝ) :
    density r = 8*r*slots (r^2) - 3 - (15/2*r^2-3/2) := by
  simp only [density, radial, slots, ev]
  push_cast
  ring

def slotCoeffs : List ℤ := [50,4,-123,700,-1505,1386,-462]

theorem slots_ev (t : ℝ) : slots t = ev t slotCoeffs / 50 := by
  simp only [slots, slotCoeffs, ev]
  push_cast
  ring

theorem slots_mass : (∫ t in (0:ℝ)..1, slots t) = 1 := by
  have h := primitive_spec slotCoeffs 0 (by decide)
  simp only [pow_zero, one_mul] at h
  rw [show primitive 0 slotCoeffs = 50*common by decide +kernel] at h
  simp only [slots_ev, intervalIntegral.integral_div, h, Int.cast_mul, Int.cast_ofNat]
  have hc := common_pos
  field_simp

theorem slots_mean : (∫ t in (0:ℝ)..1, t * slots t) = 1/2 := by
  have h := primitive_spec slotCoeffs 1 (by decide)
  rw [show primitive 1 slotCoeffs = 25*common by decide +kernel] at h
  simp only [pow_one] at h
  simp only [slots_ev, mul_div_assoc', intervalIntegral.integral_div, h, Int.cast_mul, Int.cast_ofNat]
  have hc := common_pos
  field_simp
  <;> ring

end ProjectiveMomentLifting.Cyclic
