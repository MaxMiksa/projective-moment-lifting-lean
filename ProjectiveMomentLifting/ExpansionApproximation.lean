import ProjectiveMomentLifting.ExpansionProjection
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Uniform approximation in the squared coordinate and best approximation
in the radial mean square. -/

noncomputable section
namespace ProjectiveMomentLifting.Expansion
open Cyclic Filter Topology
set_option maxHeartbeats 1500000

variable {P : ℕ → ℝ → ℝ}

theorem span_polynomial (h : Family P) (p : Polynomial ℝ) :
    (fun t => p.eval t) ∈ Submodule.span ℝ (Set.range P) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Submodule.add_mem _ hp hq
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact Submodule.smul_mem _ c (h.span k)

theorem uniform_approx (h : Family P) {δ : ℝ} (hd : 0 < δ) :
    ∃ f ∈ Submodule.span ℝ (Set.range P),
      ∀ r ∈ Set.Icc (0:ℝ) 1, |density r - f (r^2)| < δ := by
  let g : C(Set.Icc (0:ℝ) 1,ℝ) :=
    ⟨fun t => density (Real.sqrt t.val),
      density_cont.comp (Real.continuous_sqrt.comp continuous_subtype_val)⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 g δ hd
  refine ⟨_,span_polynomial h p,?_⟩
  intro r hr
  let t : Set.Icc (0:ℝ) 1 := ⟨r^2,sq_nonneg _,by nlinarith [hr.1,hr.2]⟩
  have e := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm
    (p.toContinuousMapOn (Set.Icc (0:ℝ) 1) - g) t) hp
  change ‖p.eval (r^2) - density (Real.sqrt (r^2))‖ < δ at e
  rw [Real.sqrt_sq hr.1,Real.norm_eq_abs,abs_sub_comm] at e
  exact e

theorem eventual_orth (h : Family P) {f : ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range P)) :
    Continuous (fun r : ℝ => f (r^2)) ∧
      ∀ᶠ N : ℕ in atTop, pair (fun r => f (r^2)) (error P (Finset.Icc 2 N)) = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    refine ⟨mode_cont h k,?_⟩
    filter_upwards [eventually_ge_atTop k] with N hN
    rw [pair_symm]
    exact error_orth h _ k (by simp only [Finset.mem_Icc]; omega)
  | zero =>
    exact ⟨continuous_const,Eventually.of_forall fun N => by simp [pair]⟩
  | add f g _ _ ih jh =>
    refine ⟨ih.1.add jh.1,?_⟩
    filter_upwards [ih.2,jh.2] with N u v
    have e := error_cont h (Finset.Icc 2 N)
    simp only [Pi.add_apply,pair,add_mul] at u v ⊢
    rw [intervalIntegral.integral_add ((ih.1.mul e).intervalIntegrable _ _)
      ((jh.1.mul e).intervalIntegrable _ _),u,v,add_zero]
  | smul c f _ ih =>
    refine ⟨continuous_const.mul ih.1,?_⟩
    filter_upwards [ih.2] with N u
    simp only [Pi.smul_apply,smul_eq_mul,pair,mul_assoc] at u ⊢
    rw [intervalIntegral.integral_const_mul,u,mul_zero]

theorem best (h : Family P) (s : Finset ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (ho : pair f (error P s) = 0) :
    pair (error P s) (error P s) ≤ pair (fun r => density r - f r)
      (fun r => density r - f r) := by
  let u := fun r => density r - f r
  let v := error P s
  have hu : Continuous u := density_cont.sub hf
  have hv := error_cont h s
  have e : pair u v = pair v v := by
    rw [error_energy h s,pair_symm v density]
    exact (pair_sub density_cont hf hv).trans (by rw [ho,sub_zero])
  have k := pair_nonneg (fun r => u r - v r)
  rw [pair_sub hu hv (hu.sub hv),pair_symm u,pair_symm v,pair_sub hu hv hu,
    pair_sub hu hv hv,pair_symm v u,e] at k
  change pair v v ≤ pair u u
  linarith

theorem converge (h : Family P) :
    Tendsto (fun N : ℕ => ∫ r in (0:ℝ)..1,
      (density r - ∑ k ∈ Finset.Icc 2 N, coeff P k * P k (r^2))^2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨f,hf,hnear⟩ := uniform_approx h (Real.sqrt_pos.mpr (half_pos he))
  obtain ⟨hc,ho⟩ := eventual_orth h hf
  filter_upwards [ho] with N hN
  let v := error P (Finset.Icc 2 N)
  rw [Real.dist_eq,sub_zero]
  simp only [pow_two (density _ - _)]
  change |pair v v| < ε
  rw [abs_of_nonneg (pair_nonneg v)]
  refine lt_of_le_of_lt (best h _ hc hN) ?_
  let u := fun r : ℝ => density r - f (r^2)
  have hu : Continuous u := density_cont.sub hc
  have e : pair u u ≤ ∫ _ in (0:ℝ)..1, ε/2 := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hu.mul hu).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro r hr
    have hn : |u r| < Real.sqrt (ε/2) := hnear r hr
    rw [← pow_two,← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hn.le 2).trans_eq
      (Real.sq_sqrt (half_pos he).le)
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at e
  exact lt_of_le_of_lt e (half_lt_self he)

end ProjectiveMomentLifting.Expansion
