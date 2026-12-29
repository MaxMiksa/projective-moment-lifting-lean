import ProjectiveMomentLifting.HigherLiftStabilizer

/-! Orthogonal columns yield precisely the opposite beta tilt. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open PlaneBudget HigherBeta PlaneMoments
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E) {x z : E}

omit [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] in
theorem pull_height (u : G) (r z : E) :
    height 𝕜 r (u.val z) = height 𝕜 z ((u⁻¹).val r) := by
  rw [height,height,norm_inner_symm,← unitary.inner_map_map u z ((u⁻¹).val r)]
  have he : u.val ((u⁻¹).val r) = r := by
    change (u*u⁻¹).val r = r
    rw [mul_inv_cancel]
    rfl
  rw [he]

set_option maxHeartbeats 700000 in
theorem rotated_wave (x : E) (hz : ‖z‖ = 1) (hs : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (i : ℕ) (u : G) :
    (∫ v : fixer 𝕜 x, wave 𝕜 p μ i 0 (u.val ((v⁻¹).val.val z)) ∂uniform (fixer 𝕜 x)) =
      (∫ r, average 𝕜 x (fun y => height 𝕜 z y ^ i) ((u⁻¹).val r) ∂μ) / mass p i 0 - 1 := by
  let y := fun v : fixer 𝕜 x => u.val ((v⁻¹).val.val z)
  have hy : Continuous y := u.val.continuous.comp
    ((eval_cont z).comp (continuous_subtype_val.comp continuous_inv))
  have hy' (v) : ‖y v‖ = 1 := by simp [y,unitary.norm_map,hz]
  have hi : Integrable (Function.uncurry (fun (v : fixer 𝕜 x) r => height 𝕜 r (y v)^i))
      ((uniform (fixer 𝕜 x)).prod μ) := by
    letI := FiniteDimensional.proper 𝕜 E
    have hm : Continuous (fun q : fixer 𝕜 x × E => height 𝕜 q.2 (y q.1)^i) :=
      ((continuous_snd.inner (hy.comp continuous_fst)).norm.pow 2).pow _
    apply (integrable_const (1:ℝ)).mono' hm.measurable.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with q hq
    simpa only [Function.uncurry,Real.norm_eq_abs,monomial,pow_zero,mul_one] using
      bound_monomial i 0 (height_mem (𝕜 := 𝕜) hq (hy' q.1))
  simp only [wave,monomial,pow_zero,mul_one]
  have hv : Integrable (fun v => ∫ r, height 𝕜 r (y v)^i ∂μ) (uniform (fixer 𝕜 x)) :=
    hi.integral_prod_left
  change (∫ v, (∫ r, height 𝕜 r (y v)^i ∂μ)/mass p i 0 - 1 ∂uniform (fixer 𝕜 x)) = _
  rw [integral_sub (hv.div_const (mass p i 0)) (integrable_const (1:ℝ)),
    integral_div,integral_integral_swap hi]
  have e (r : E) (v : fixer 𝕜 x) :
      height 𝕜 r (y v) = height 𝕜 z (v.val.val ((u⁻¹).val r)) := by
    unfold y
    rw [pull_height u,height,norm_inner_symm]
    change height 𝕜 ((u⁻¹).val r) ((v.val⁻¹).val z) = _
    rw [pull_height,inv_inv]
  change (∫ r, ∫ v, height 𝕜 r (y v)^i ∂uniform (fixer 𝕜 x) ∂μ)/_ - _ = _
  simp [e,Haar.average]

include b in
theorem perpendicular_pairing (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (ho : ip x z = 0)
    (hs : ∀ᵐ r ∂μ, ‖r‖ = 1) (hf : Measurable f) (hc : ∀ y, |f y| ≤ C) (i : ℕ) :
    pairing 𝕜 x z f (wave 𝕜 p μ i 0) = pairing 𝕜 x x f (wave 𝕜 p μ 0 i) := by
  rw [stabilize x hz hf hc (wave_meas p μ i 0) (wave_bound p hs i 0),pairing]
  apply integral_congr_ae
  filter_upwards with u
  rw [rotated_wave p x hz hs i u]
  congr 1
  unfold wave
  congr 1
  rw [div_eq_div_iff (mass_pos p i 0).ne' (mass_pos p 0 i).ne',
    ← integral_mul_const,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hs] with r hr
  rw [orthogonal_row hx hz ho ((unitary.norm_map u⁻¹ r).trans hr),pull_height u,monomial,
    pow_zero,one_mul,mul_assoc,mul_comm _ (mass p 0 i),orthogonal_mass p b hn hx hz ho]

end ProjectiveMomentLifting.HigherLift
