import ProjectiveMomentLifting.HigherLiftInputs

/-! Reduction of the midpoint to a scalar power of a rotationally invariant variable. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open HigherBeta PlaneMoments
open scoped ComplexConjugate
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)
variable {x z r : E}

def multiplicity (p : Plan) (i k : ℕ) : ℝ :=
  ((if p.n=2 then (2*i).choose (2*k) else (i.choose k)^2 : ℕ) : ℝ)

/-- A scalar angular identity. It contains neither a dimension-dependent law
nor an observable on the sphere. -/
def Circular (𝕜 : Type*) [RCLike 𝕜] (p : Plan) :=
  ∀ (Ω : Type*) [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : 𝕜) (Z : Ω → 𝕜), Continuous Z → (∀ c : 𝕜, ‖c‖ = 1 → ∀ g : 𝕜 → ℝ,
      (∫ ω, g (c * Z ω) ∂ν) = ∫ ω, g (Z ω) ∂ν) →
    ∀ i, 2 ≤ i → i ≤ p.j →
    (∫ ω, (‖A + Z ω‖^2)^i ∂ν) =
      ∑ k ∈ Finset.range (i+1), multiplicity p i k * (‖A‖^2)^k *
        (∫ ω, (‖Z ω‖^2)^(i-k) ∂ν)

omit [MeasurableSpace E] [BorelSpace E] in
theorem transverse (ho : ip x w = 0)
    (z : E) (d : 𝕜) (c : 𝕜) (hc : ‖c‖ = 1) (g : 𝕜 → ℝ) :
    (∫ v : fixer 𝕜 x, g (c * (d * ip z (v.val.val w))) ∂uniform (fixer 𝕜 x)) =
      ∫ v : fixer 𝕜 x, g (d * ip z (v.val.val w)) ∂uniform (fixer 𝕜 x) := by
  have he : ‖w‖ = ‖c • w‖ := by rw [norm_smul,hc,one_mul]
  let u : fixer 𝕜 x := ⟨rotation 𝕜 he,by
    change (rotation 𝕜 he).val x = x
    have he' : ip (w-c • w) x = 0 := by
      rw [← inner_conj_symm,inner_sub_right,inner_smul_right,ho,mul_zero,sub_zero,map_zero]
    rw [rotation_apply,he',zero_div,zero_smul,sub_zero]⟩
  rw [← integral_mul_right_eq_self (μ := uniform (fixer 𝕜 x))
    (fun v : fixer 𝕜 x => g (d * ip z (v.val.val w))) u]
  apply integral_congr_ae
  filter_upwards with v
  change _ = g (d * ip z (v.val.val (u.val.val w)))
  rw [show u.val.val w = c • w from rotation_self he,map_smul,inner_smul_right,mul_left_comm]

omit [MeasurableSpace E] [BorelSpace E] in
theorem reciprocal (x w z : E) (i : ℕ) :
    average 𝕜 x (fun y => height 𝕜 z y ^ i) w =
    average 𝕜 x (fun y => height 𝕜 w y ^ i) z := by
  let U := fixer 𝕜 x
  haveI : (uniform U).IsInvInvariant := by
    constructor
    apply Eq.symm
    apply (Measure.haarMeasure_eq_iff (whole U) _).mpr
    change (uniform U).map Inv.inv Set.univ = 1
    rw [Measure.map_apply measurable_inv MeasurableSet.univ,Set.preimage_univ,measure_univ]
  unfold Haar.average
  simp_rw [pull_height (𝕜 := 𝕜) (r := z) (z := w)]
  exact integral_inv_eq_self (fun v : U => height 𝕜 w (v.val.val z)^i) (uniform U)

include b in
theorem transverse_moment (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    (hz : ‖z‖ = 1) (he : height 𝕜 x z = 1/2) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    (∫ v : fixer 𝕜 x, (‖(Real.sqrt s : 𝕜) * ip z (v.val.val w)‖^2)^i ∂uniform (fixer 𝕜 x)) =
      s^i * ((1/2)^i * (mass p i 0 / mass p 0 i)) := by
  simp only [norm_mul,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt hs,integral_const_mul]
  change s^i * average 𝕜 x (fun y => height 𝕜 z y ^ i) w = _
  have hm := orthogonal_mass p b hn hx hw ho i
  rw [reciprocal,orthogonal_row hx hw ho hz,he,show (1:ℝ)-1/2=1/2 by norm_num,
    ← hm,mul_div_cancel_left₀ _ (mass_pos p 0 i).ne']

end ProjectiveMomentLifting.HigherLift
