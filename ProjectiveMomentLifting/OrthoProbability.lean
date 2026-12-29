import ProjectiveMomentLifting.OrthoMeasures
import ProjectiveMomentLifting.OrthoCaps

noncomputable section
namespace ProjectiveMomentLifting.OrthoLaw
open Quotient MeasureTheory OrthoRows
variable {K : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K] {d : ℕ}

private theorem unit_mass (μ : Measure (Square K d)) [IsFiniteMeasure μ]
    (h : (∫ _ : Square K d, (1:ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  simp only [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),h,ENNReal.ofReal_one]⟩

theorem probabilities (β : Measure (Frames K d)) [IsProbabilityMeasure β] (j : Fin d)
    (hflat : ∀ᵐ y ∂β, y.val j = s K d) (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    IsProbabilityMeasure (main β j a) ∧ IsProbabilityMeasure (neg K d) ∧
    IsProbabilityMeasure (rem β j a) ∧ IsProbabilityMeasure (opp K d a) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm : Measurable (fun _ : Square K d => (1:ℝ)) := measurable_const
  have hb : ∀ _ : Square K d, |(1:ℝ)| ≤ 1 := fun _ => by norm_num
  refine ⟨unit_mass _ ?_,unit_mass _ ?_,unit_mass _ ?_,unit_mass _ ?_⟩
  · rw [integral_main β j hflat hd ha ha1 hm hb]
    simp [q]
    field_simp <;> ring
  · rw [integral_neg hm hb]
    simp [dp.ne']
    all_goals field_simp
  · rw [integral_rem β j hflat hd ha ha1 hm hb]
    simp [q]
    field_simp <;> ring
  · rw [integral_opp hd ha ha1 hm hb]
    simp
    all_goals field_simp <;> ring

end ProjectiveMomentLifting.OrthoLaw
