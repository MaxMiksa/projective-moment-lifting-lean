import ProjectiveMomentLifting.HigherLiftWave

/-! Averaging over the stabilizer of one column in an ordered pair. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open PlaneBudget HigherBeta
variable {x z : E} {ψ : E → ℝ}

theorem stabilize (x : E) (hz : ‖z‖ = 1)
    (hf : Measurable f) (hc : ∀ y, |f y| ≤ C)
    (hψ : Measurable ψ) (hB : ∀ y, ‖y‖ = 1 → |ψ y| ≤ B) :
    pairing 𝕜 x z f ψ = ∫ u : G, f (u.val x) *
      (∫ v : fixer 𝕜 x, ψ (u.val ((v⁻¹).val.val z)) ∂uniform (fixer 𝕜 x)) ∂uniform G := by
  let F := fun u : G => f (u.val x) * ψ (u.val z)
  have hm : Measurable F :=
    (hf.comp (eval_cont _).measurable).mul (hψ.comp (eval_cont _).measurable)
  have hi : Integrable (Function.uncurry (fun (u : G) (v : fixer 𝕜 x) => F (u*v.val⁻¹)))
      ((uniform G).prod (uniform (fixer 𝕜 x))) := by
    have hv : Continuous (fun q : G × fixer 𝕜 x => q.1*q.2.val⁻¹) :=
      continuous_fst.mul (continuous_subtype_val.comp continuous_snd).inv
    apply bounded_integral (hm.comp hv.measurable) (C := C*B)
    intro q
    simp only [Function.comp_apply,F,abs_mul]
    exact mul_le_mul (hc _) (hB _ ((unitary.norm_map _ _).trans hz)) (abs_nonneg _)
      ((abs_nonneg _).trans (hc x))
  calc
    _ = ∫ v : fixer 𝕜 x, ∫ u : G, F (u*v.val⁻¹) ∂uniform G ∂uniform (fixer 𝕜 x) := by
      simp_rw [integral_mul_right_eq_self F]
      simp [F,pairing]
    _ = _ := by
      rw [← integral_integral_swap hi]
      apply integral_congr_ae
      filter_upwards with u
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with v
      change f (u.val ((v⁻¹).val.val x)) * ψ (u.val ((v⁻¹).val.val z)) = _
      rw [show (v⁻¹).val.val x = x from (v⁻¹).property]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem power_phase (z : E) (i : ℕ) : Phase (fun r => height 𝕜 z r ^ i) 𝕜 := by
  intro c hc y
  simp only [height,inner_smul_right,norm_mul,hc,one_mul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem orthogonal_row (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (ho : ip x z = 0)
    {r : E} (hr : ‖r‖ = 1) (i : ℕ) :
    average 𝕜 x (fun y => height 𝕜 z y ^ i) r =
      (1 - height 𝕜 x r)^i * average 𝕜 x (fun y => height 𝕜 z y ^ i) z := by
  have ho' : ip z x = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have ht := height_mem (𝕜 := 𝕜) hx hr
  rw [← profile_eq hx hz ho (power_phase z i) hr,profile,Haar.average,Haar.average,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [meridian,map_add,map_smul,map_smul,show v.val.val x = x from v.property]
  unfold height at ht
  simp only [height,inner_add_right,inner_smul_right,ho',mul_zero,zero_add,norm_mul,
    RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht.2)]

theorem sphere_monomial (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (ho : ip x z = 0)
    {r : E} (hr : ‖r‖ = 1) (k l : ℕ) :
    (∫ y, monomial k l (height 𝕜 r y) ∂sphere 𝕜 x) = mass p k l := by
  have he : Module.finrank 𝕜 E = p.d := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hd : 2 ≤ Module.finrank 𝕜 E := by have := dim p;omega
  have h := latitude_disintegration hd hn hx hz ho hr (f := fun _ => (1:ℝ))
    measurable_const (fun _ _ _ => rfl) (C := 1) (by simp)
    (measurable_monomial k l) (B := 1) (fun _ ht => bound_monomial k l ht)
  rw [he] at h
  simpa [mass] using h.symm


theorem orthogonal_mass (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (ho : ip x z = 0) (i : ℕ) :
    mass p 0 i * average 𝕜 x (fun y => height 𝕜 z y ^ i) z = mass p i 0 := by
  let g := fun y => if ‖y‖ = 1 then height 𝕜 z y ^ i else 0
  have hm : Measurable g := Measurable.ite
    (isClosed_eq continuous_norm continuous_const).measurableSet
    ((height_cont _).measurable.pow_const _) measurable_const
  have hb (y) : |g y| ≤ 1 := by
    unfold g
    split
    next hy => simpa [monomial] using bound_monomial i 0 (height_mem (𝕜 := 𝕜) hz hy)
    next => simp
  have e := average_integral (𝕜 := 𝕜) x x hm hb
  rw [← sphere_monomial p b hn hx hz ho hx 0 i,
    ← sphere_monomial p b hn hx hz ho hz i 0,← integral_mul_const]
  refine Eq.trans ?_ (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards [Haar.support (𝕜 := 𝕜) hx] with y hy
    simp only [monomial,pow_zero,one_mul,← orthogonal_row hx hz ho hy]
    unfold Haar.average g
    simp [unitary.norm_map,hy]
  · apply integral_congr_ae
    filter_upwards [Haar.support (𝕜 := 𝕜) hx] with y hy
    simp [g,hy,monomial]

end ProjectiveMomentLifting.HigherLift
