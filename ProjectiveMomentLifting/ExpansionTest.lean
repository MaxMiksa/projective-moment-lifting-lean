import ProjectiveMomentLifting.Expansion
import ProjectiveMomentLifting.SpectralMass

/-! Testing radial convergence against bounded measurable functions. -/

noncomputable section
namespace ProjectiveMomentLifting.Expansion
open Filter Topology MeasureTheory Haar JointBound Cyclic

set_option maxHeartbeats 1500000

variable {P : ℕ → ℝ → ℝ} {x : Space} {f : Space → ℝ} {C : ℝ}

private theorem test_int (x : Space) (hf : Measurable f) (hc : ∀ y, |f y| ≤ C)
    {g : Space → ℝ} (hg : Continuous g) :
    Integrable (fun y => f y * g y) (sphere ℝ x) := by
  apply ((sphereInt x hg).abs.const_mul C).mono' (hf.mul hg.measurable).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hc y) (abs_nonneg _)

private theorem test_sq (x : Space) (hf : Measurable f) (hc : ∀ y, |f y| ≤ C)
    {g : Space → ℝ} (hg : Continuous g) :
    (∫ y, f y * g y ∂sphere ℝ x)^2 ≤ C^2 * ∫ y, g y ^ 2 ∂sphere ℝ x := by
  let m := ∫ y, f y * g y ∂sphere ℝ x
  have i := test_int x hf hc hg
  have j := (sphereInt x (hg.pow 2)).const_mul (C^2)
  have e := integral_mono
    (show Integrable (fun y => 2*m*(f y*g y)) (sphere ℝ x) from i.const_mul _)
    (show Integrable (fun y => C^2*g y^2 + m^2) (sphere ℝ x) from j.add (integrable_const _))
    (fun y => by
      have hs : (f y)^2 ≤ C^2 := by
        nlinarith [mul_self_le_mul_self (abs_nonneg _) (hc y),sq_abs (f y)]
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (g y)),sq_nonneg (m-f y*g y)])
  rw [integral_const_mul,integral_add j (integrable_const _),integral_const_mul,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at e
  change 2*m*m ≤ _ at e
  change m^2 ≤ _
  linarith

def remainder (P : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) :=
  density (Real.sqrt t) - ∑ k ∈ Finset.Icc 2 N, coeff P k * P k t

theorem remainder_cont (h : Family P) (N : ℕ) : Continuous (remainder P N) :=
  (density_cont.comp Real.continuous_sqrt).sub
    (continuous_finset_sum _ fun k _ => continuous_const.mul (h.cont k))

theorem remainder_limit (h : Family P) (hx : ‖x‖ = 1) :
    Tendsto (fun N : ℕ => ∫ y, (remainder P N (height ℝ x y))^2 ∂sphere ℝ x)
      atTop (𝓝 0) := by
  refine (converge h).congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  have hg : Continuous (fun t => (remainder P N t)^2) := (remainder_cont h N).pow 2
  rw [sphereScalar hx hx hg]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le zero_le_one] at hr
  simp only [remainder,Real.sqrt_sq hr.1]

theorem test_error (h : Family P) (x : Space) (hf : Measurable f)
    (hc : ∀ y, |f y| ≤ C) (N : ℕ) :
    (∫ y, f y * remainder P N (height ℝ x y) ∂sphere ℝ x) =
      (∫ y, f y * density (Real.sqrt (height ℝ x y)) ∂sphere ℝ x) -
      ∑ k ∈ Finset.Icc 2 N, coeff P k * (∫ y, f y * P k (height ℝ x y) ∂sphere ℝ x) := by
  have ht : Continuous (height ℝ x) := height_cont x
  have i := test_int x hf hc (density_cont.comp (Real.continuous_sqrt.comp ht))
  have j (k : ℕ) : Integrable (fun y => coeff P k * (f y * P k (height ℝ x y)))
      (sphere ℝ x) := (test_int x hf hc ((h.cont k).comp ht)).const_mul _
  have e (y : Space) : f y * remainder P N (height ℝ x y) =
      f y * density (Real.sqrt (height ℝ x y)) -
        ∑ k ∈ Finset.Icc 2 N, coeff P k * (f y * P k (height ℝ x y)) := by
    rw [remainder,mul_sub,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [e]
  simp only [Function.comp_def] at i
  rw [integral_sub i (integrable_finset_sum _ fun k _ => j k),
    integral_finset_sum _ (fun k _ => j k)]
  simp_rw [integral_const_mul]

theorem test_limit (h : Family P) {x : Space} (hx : ‖x‖ = 1) {f : Space → ℝ}
    (hf : Measurable f) {C : ℝ} (hc : ∀ y, |f y| ≤ C) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 2 N, coeff P k *
      (∫ y, f y * P k (height ℝ x y) ∂sphere ℝ x)) atTop
      (𝓝 (∫ y, f y * density (Real.sqrt (height ℝ x y)) ∂sphere ℝ x)) := by
  have u := (remainder_limit h hx).const_mul (C^2)
  rw [mul_zero] at u
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [u.eventually (gt_mem_nhds (pow_pos he 2))] with N hN
  have e := test_sq x hf hc ((remainder_cont h N).comp (height_cont (𝕜 := ℝ) x))
  simp only [Function.comp_apply] at e
  have b := lt_of_le_of_lt e hN
  rw [test_error h x hf hc] at b
  rw [dist_comm,Real.dist_eq]
  rw [← sq_abs] at b
  exact lt_of_not_ge fun he' => (not_le.mpr b) (by nlinarith)

end ProjectiveMomentLifting.Expansion
