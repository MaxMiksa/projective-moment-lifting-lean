import ProjectiveMomentLifting.CompressionLimit
import Mathlib.Analysis.RCLike.Lemmas

/-! Two-sided finite bounds and a comparison with the logarithmic rate. -/
noncomputable section
namespace ProjectiveMomentLifting.Sampling
open Rates Finite Filter Asymptotics Real
variable (K : Type) [RCLike K]

theorem field_shape :
    ∃ n : ℕ, (n = 2 ∨ n = 1) ∧ GammaRatio.shape K = 1/(n:ℝ) := by
  have hu := RCLike.finrank_le_two K
  have hl : 0 < Module.finrank ℝ K := Module.finrank_pos
  rcases (show Module.finrank ℝ K = 1 ∨ Module.finrank ℝ K = 2 by omega) with h|h
  · exact ⟨2,Or.inl rfl,by norm_num [GammaRatio.shape,h]⟩
  · exact ⟨1,Or.inr rfl,by norm_num [GammaRatio.shape,h]⟩

theorem interval {d N : ℕ} (had : admissible d N) :
    2 ≤ Cquot K d ∧ Cquot K d ≤ 2 + slack d N + empirical N := by
  obtain ⟨n,hn,hs⟩ := field_shape K
  have hd := large_dimension had
  let p : Grouped.Plan := ⟨d,n,by omega⟩
  have h := OrbitLaw.grouped_quotient K p hs
  exact ⟨le_csSup (Intervals.bounded h.1) (Slopes.ratio_two K (by omega)),
    quotient n hn hs had⟩

theorem convergence :
    (fun d => Cquot K d - 2) =O[atTop] rate ∧ Tendsto (Cquot K) atTop (nhds 2) := by
  obtain ⟨n,hn,hs⟩ := field_shape K
  exact limit K n hn hs

theorem rate_log : rate =o[atTop] (fun d : ℕ => 1 / log (d:ℝ)) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (isLittleO_iff_tendsto' _).mpr
  · have h := (isLittleO_log_rpow_rpow_atTop (3/2) (show (0:ℝ)<1/7 by norm_num)).tendsto_div_nhds_zero
    apply (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards [hl.eventually (eventually_ge_atTop 1)] with d hd
    simp only [Function.comp_apply] at hd
    have hh : (log (d:ℝ))^(3/2:ℝ) = (log (d:ℝ))^(1/2:ℝ) * log (d:ℝ) := by
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add (by linarith),Real.rpow_one]
    simp only [Function.comp_apply,rate,Real.sqrt_eq_rpow,Real.rpow_neg (Nat.cast_nonneg d),hh]
    simp [div_eq_inv_mul,mul_assoc,mul_comm,mul_left_comm]
  · filter_upwards [hl.eventually (eventually_ge_atTop 1)] with d hd
    simp only [Function.comp_apply] at hd
    exact fun he => False.elim ((ne_of_gt (one_div_pos.mpr (by linarith : 0 < log (d:ℝ)))) he)

theorem logarithmic :
    (fun d => Cquot K d - 2) =o[atTop] (fun d : ℕ => 1 / log (d:ℝ)) :=
  (convergence K).1.trans_isLittleO rate_log

end ProjectiveMomentLifting.Sampling
