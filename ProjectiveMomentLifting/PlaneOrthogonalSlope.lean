import ProjectiveMomentLifting.PlaneMomentsFourth
import ProjectiveMomentLifting.HigherLiftRow

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {x w : E} {μ : Measure E} [IsProbabilityMeasure μ]

theorem compact_mean_integrable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact bounded_integral hf.measurable (fun t => hC t (Set.mem_univ t))

/-- Moving the stabilizer to the first argument leaves only its
orthogonal component in the conditional fourth moment. -/
theorem stabilizer_fourth (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    (u : G) (r : E) :
    (∫ v : fixer 𝕜 x, RCLike.re (ip r (u.val ((v⁻¹).val.val w)))^4 ∂uniform (fixer 𝕜 x)) ≤
      (mass p 2 0 / mass p 0 2) * ‖r‖^4 := by
  by_cases hr : r = 0
  · simp [hr]
  let y := fun v : fixer 𝕜 x => u.val ((v⁻¹).val.val w)
  have hy : Continuous y := u.val.continuous.comp
    ((eval_cont w).comp (continuous_subtype_val.comp continuous_inv))
  have hi : Continuous (fun v => ip r (y v)) := continuous_const.inner hy
  have ha := compact_mean_integrable (ν := uniform (fixer 𝕜 x))
    ((RCLike.continuous_re.comp hi).pow 4)
  have hb := compact_mean_integrable (ν := uniform (fixer 𝕜 x)) ((hi.norm.pow 2).pow 2)
  have bound (v) : RCLike.re (ip r (y v)) ^ 4 ≤ height 𝕜 r (y v) ^ 2 := by
    rw [height,← pow_mul]
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_re_le_norm _) 4
  refine (integral_mono ha hb bound).trans ?_
  let z := ((‖r‖:𝕜)⁻¹) • r
  have hz : ‖z‖ = 1 := by simp [z,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
  have hrz : (‖r‖:𝕜) • z = r := by
    unfold z
    rw [smul_smul,mul_inv_cancel₀ (by simpa using hr),one_smul]
  have eq (v : fixer 𝕜 x) :
      height 𝕜 r (y v)^2 =
      (height 𝕜 w (v.val.val ((u⁻¹).val z)))^2 * ‖r‖^4 := by
    have h₀ : height 𝕜 r (y v) = ‖r‖^2 * height 𝕜 z (y v) := by
      conv_lhs => rw [← hrz]
      simp only [height,inner_smul_left,RCLike.conj_ofReal,norm_mul,RCLike.norm_ofReal,
        abs_norm,mul_pow]
    have h₁ : height 𝕜 z (y v) = height 𝕜 w (v.val.val ((u⁻¹).val z)) := by
      unfold y
      rw [pull_height u,height,norm_inner_symm]
      change height 𝕜 ((u⁻¹).val z) ((v.val⁻¹).val w) = _
      rw [pull_height,inv_inv]
    rw [h₀,h₁]
    ring
  change (∫ v, height 𝕜 r (y v)^2 ∂uniform (fixer 𝕜 x)) ≤ _
  simp_rw [eq]
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change Haar.average 𝕜 x (fun t => height 𝕜 w t ^ 2) ((u⁻¹).val z) ≤ _
  have ht := (unitary.norm_map u⁻¹ z).trans hz
  rw [orthogonal_row hx hw ho ht]
  have hm := orthogonal_mass p b hn hx hw ho 2
  have hm' : Haar.average 𝕜 x (fun t => height 𝕜 w t ^ 2) w = mass p 2 0 / mass p 0 2 :=
    (eq_div_iff (mass_pos p 0 2).ne').mpr ((mul_comm _ _).trans hm)
  rw [hm']
  have h := height_mem (𝕜 := 𝕜) hx ht
  exact mul_le_of_le_one_left (div_nonneg (mass_pos p 2 0).le (mass_pos p 0 2).le)
    (pow_le_one₀ (sub_nonneg.mpr h.2) (sub_le_self _ h.1))

theorem conditional_fourth (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    (hs : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (hiso : ∀ y : E, ‖y‖ = 1 → (p.d:ℝ)*(∫ r, height 𝕜 r y ∂μ) = 1)
    {i : ℕ} (hi : 1 ≤ i) (u : G) :
    (p.d:ℝ)^2 * (∫ v : fixer 𝕜 x, velocity 𝕜 μ i
      (u.val x, u.val ((v⁻¹).val.val w)) ^ 4 ∂uniform (fixer 𝕜 x)) ≤
      (mass p 2 0 / mass p 0 2) * (∫ r, height 𝕜 r (u.val x)^(4*i-2) ∂μ) := by
  obtain ⟨r,hr⟩ := represent_slope 𝕜 hs i (u.val x)
  have hd : 0 < (p.d:ℝ) := by exact_mod_cast (show 0 < p.d by have := dim p;omega)
  have h : (p.d:ℝ)^2*‖r‖^4 ≤ ∫ t, height 𝕜 t (u.val x)^(4*i-2) ∂μ := by
    by_cases hz : r = 0
    · rw [hz,norm_zero,zero_pow (by decide : 4 ≠ 0),mul_zero]
      exact integral_nonneg fun t => by unfold height; positivity
    obtain ⟨v,hv,he⟩ := maximizing (𝕜 := 𝕜) hz
    rw [← he,← hr]
    exact isotropic_slope hd hs hiso hi _ _ hv
  simp only [velocity,hr]
  refine (mul_le_mul_of_nonneg_left (stabilizer_fourth p b hn hx hw ho u r)
    (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (mass_pos p 2 0).le (mass_pos p 0 2).le)

end ProjectiveMomentLifting.PlaneMoments
