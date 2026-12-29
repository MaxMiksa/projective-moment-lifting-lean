import ProjectiveMomentLifting.CyclicRadial

noncomputable section
namespace ProjectiveMomentLifting.Cyclic

theorem density_mass : (∫ r in (0:ℝ)..1, density r) = 0 := by
  have h := primitive_spec radial 0 (by decide)
  simp only [pow_zero, one_mul] at h
  rw [show primitive 0 radial = 0 by decide +kernel] at h
  simp only [density, intervalIntegral.integral_div, h, Int.cast_zero, zero_div]

theorem density_moment : (∫ r in (0:ℝ)..1, r^2 * density r) = 0 := by
  have h := primitive_spec radial 2 (by decide)
  rw [show primitive 2 radial = 0 by decide +kernel] at h
  simp only [density, mul_div_assoc', intervalIntegral.integral_div, h, Int.cast_zero, zero_div]

theorem density_norm : (∫ r in (0:ℝ)..1, density r ^ 2) =
    (productMoment 0 1 radial:ℝ) / common / 50^2 := by
  have h := product_spec radial 0 1 (by decide)
  simp only [pow_zero, one_mul, pow_one, ← sq] at h
  simp only [density, div_pow, intervalIntegral.integral_div, h]

theorem total_spec (f : ℕ → ℤ) (n : ℕ) :
    (totalInt f n:ℝ) = ∑ i ∈ Finset.range n, (f i:ℝ) := by
  induction n with
  | zero => simp [totalInt]
  | succ n ih => rw [totalInt, Int.cast_add, ih, Finset.sum_range_succ]

theorem residual_formula :
    residual = (∫ r in (0:ℝ)..1, density r ^ 2) -
      ∑ i ∈ Finset.range 31, modeEnergy (i+2) := by
  rw [density_norm, residual, remainderNum, Int.cast_sub, sub_div, total_spec,
    div_eq_mul_inv _ (remainderDen:ℝ), div_eq_mul_inv _ (remainderDen:ℝ),
    Finset.sum_mul]
  congr 1
  · unfold remainderDen
    push_cast
    have h := common_pos
    field_simp
    <;> ring
  · apply Finset.sum_congr rfl
    intro i hi
    have h : 2*(i+2) ≤ 64 := by rw [Finset.mem_range] at hi; omega
    unfold modeEnergy remainderDen
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [show (4:ℝ)^64 = 4^(64-2*(i+2))*4^(2*(i+2)) by
      rw [← pow_add, Nat.sub_add_cancel h]]
    have hc := common_pos
    field_simp
    <;> ring

theorem spectral_tail :
    (∫ r in (0:ℝ)..1, density r ^ 2) -
      (∑ i ∈ Finset.range 31, (4*((i+2:ℕ):ℝ)+1) *
        (∫ r in (0:ℝ)..1, density r * zonal (i+2) (r^2))^2) < 49/1000000 := by
  have e := residual_lt
  rw [residual_formula] at e
  convert e using 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [mode_integral (i+2) (by rw [Finset.mem_range] at hi; omega)]

end ProjectiveMomentLifting.Cyclic
