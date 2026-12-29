import ProjectiveMomentLifting.LowLists

noncomputable section
namespace ProjectiveMomentLifting.Weighted
open MeasureTheory Real Set
set_option maxHeartbeats 1200000


theorem arcsineMass : Beta.Z (1/2) (1/2) = π := by
  have hp := Real.pi_pos
  have pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (π/2)) :
      0 < sin x ∧ 0 < cos x :=
    ⟨sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2]),
     cos_pos_of_mem_Ioo ⟨by linarith [hx.1],hx.2⟩⟩
  have im : (fun x : ℝ => sin x ^ 2) '' Ioo (0:ℝ) (π/2) = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hs,hc⟩ := pos hx
      exact ⟨by positivity, by dsimp; nlinarith [sin_sq_add_cos_sq x,pow_pos hc 2]⟩
    · intro hy
      have h : 0 < √y := sqrt_pos.mpr hy.1
      have k : √y < 1 := by nlinarith [sq_sqrt hy.1.le,hy.2]
      exact ⟨arcsin √y,⟨arcsin_pos.mpr h,arcsin_lt_pi_div_two.mpr k⟩,by
        dsimp
        rw [sin_arcsin (by linarith) k.le,sq_sqrt hy.1.le]⟩
  have e := integral_image_eq_integral_abs_deriv_smul
    (f := fun x : ℝ => sin x ^ 2) (f' := fun x => 2 * sin x * cos x)
    measurableSet_Ioo (s := Ioo (0:ℝ) (π/2))
    (by intro x _; simpa using ((hasDerivAt_sin x).pow 2).hasDerivWithinAt
          (s := Ioo (0:ℝ) (π/2)))
    (by
      intro x hx y hy he
      apply strictMonoOn_sin.injOn ⟨by linarith [hx.1],hx.2.le⟩ ⟨by linarith [hy.1],hy.2.le⟩
      dsimp at he
      nlinarith [(pos hx).1,(pos hy).1])
    (Beta.weight (1/2) (1/2))
  rw [im] at e
  rw [Beta.Z,e]
  trans ∫ _x in Ioo (0:ℝ) (π/2), (2:ℝ)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hs,hc⟩ := pos hx
    rw [smul_eq_mul,abs_of_pos (by positivity),Beta.weight,
      show (1/2:ℝ)-1 = -(1/2) by ring,
      show 1 - sin x ^ 2 = cos x ^ 2 by linarith [sin_sq_add_cos_sq x],
      rpow_neg (sq_nonneg _),rpow_neg (sq_nonneg _),← sqrt_eq_rpow,← sqrt_eq_rpow,
      sqrt_sq hs.le,sqrt_sq hc.le]
    field_simp
    ring
  · simp [Real.volume_real_Ioo, hp.le, max_eq_left (show 0 ≤ π / 2 by positivity)]
    <;> ring

theorem angularTilt (f : ℝ → ℝ) :
    (∫ t, √t * √(1-t) * f t ∂Beta.law (1/2) (1/2)) =
      (∫ t, f t ∂Beta.law 1 1) / π := by
  have hz : Beta.Z 1 1 = 1 := by
    simp [Beta.Z,Beta.weight,Real.volume_real_Ioo]
  rw [Beta.integral_law (by norm_num) (by norm_num),
    Beta.integral_law (by norm_num) (by norm_num),hz,div_one,arcsineMass]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h := ht.1
  have k := sub_pos.mpr ht.2
  simp only [Beta.weight,sub_self,rpow_zero,one_mul,
    show (1/2:ℝ)-1 = -(1/2) by ring,rpow_neg h.le,rpow_neg k.le,← sqrt_eq_rpow]
  field_simp

end ProjectiveMomentLifting.Weighted
