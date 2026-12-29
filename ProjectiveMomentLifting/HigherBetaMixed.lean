import ProjectiveMomentLifting.HigherLiftMoments

/-! Radon--Nikodym factors for simultaneous integer shifts of both beta shapes. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherBeta
open MeasureTheory Beta

def monomial (k l : ℕ) (t : ℝ) := t^k*(1-t)^l

theorem weight_shift (a b : ℝ) (k l : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    weight (a+k) (b+l) t = weight a b t * monomial k l t := by
  unfold monomial
  induction k with
  | zero =>
    simp only [Nat.cast_zero,add_zero,pow_zero,one_mul]
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.cast_succ,← add_assoc,shift_right _ _ ht,ih,pow_succ]
      ring
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,shift_left _ _ ht,ih,pow_succ]
    ring

theorem mixed_tilt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    0 < (∫ t, monomial k l t ∂law a b) ∧
    ∀ F : ℝ → ℝ, (∫ t, F t ∂law (a+k) (b+l)) =
      (∫ t, monomial k l t * F t ∂law a b) / (∫ t, monomial k l t ∂law a b) := by
  have h (F : ℝ → ℝ) : (∫ t, monomial k l t * F t ∂law a b) =
      (∫ t in Set.Ioo (0:ℝ) 1, weight (a+k) (b+l) t * F t) / Z a b := by
    rw [integral_law ha hb]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [weight_shift _ _ _ _ ht,mul_assoc]
  have he := h (fun _ => 1)
  simp only [mul_one] at he
  have hz := Z_pos ha hb
  have ht := Z_pos (show 0 < a+k by positivity) (show 0 < b+l by positivity)
  change (∫ t, monomial k l t ∂law a b) = Z (a+k) (b+l)/Z a b at he
  rw [he]
  refine ⟨div_pos ht hz,fun F => ?_⟩
  rw [integral_law (by positivity) (by positivity),h,div_div_div_cancel_right₀ hz.ne']

theorem measurable_monomial (k l : ℕ) : Measurable (monomial k l) :=
  (measurable_id'.pow_const k).mul ((measurable_const.sub measurable_id').pow_const l)

theorem bound_monomial (k l : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |monomial k l t| ≤ 1 := by
  rw [monomial,abs_mul,abs_of_nonneg (pow_nonneg ht.1 _),
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
  exact mul_le_one₀ (pow_le_one₀ ht.1 ht.2) (pow_nonneg (sub_nonneg.mpr ht.2) _)
    (pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1))

end ProjectiveMomentLifting.HigherBeta
