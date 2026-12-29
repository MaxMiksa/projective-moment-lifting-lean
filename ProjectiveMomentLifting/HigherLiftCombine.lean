import ProjectiveMomentLifting.HigherLiftAngular
import ProjectiveMomentLifting.PlaneMomentsCoefficient

noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw HigherBeta PlaneMoments
universe u v
variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

def Normalization (p : Plan) :=
  ∀ k l i, k+l=i → multiplicity p i k * (mass p l 0 / mass p 0 l) * mass p k l =
    (i.choose k : ℝ)*mass p i 0

theorem normalization : Normalization p :=
  fun _ _ _ h => coefficient_mass p h

theorem combine (h : Normalization p) (t : ℝ) (i : ℕ) :
    (∑ k ∈ Finset.range (i+1), multiplicity p i k * (t*(1/2))^k *
      ((1-t)^(i-k) * ((1/2)^(i-k) * (mass p (i-k) 0 / mass p 0 (i-k))))) / mass p i 0 - 1 =
      mix i (fun k l => monomial k l t / mass p k l - 1) := by
  have hc : (∑ k ∈ Finset.range (i+1), (i.choose k:ℝ)) = 2^i := by
    exact_mod_cast Nat.sum_range_choose i
  unfold mix
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hc,sub_div,div_self (by positivity : (2:ℝ)^i ≠ 0)]
  congr 1
  rw [Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have he : k+(i-k) = i := by have := Finset.mem_range.mp hk;omega
  have e := h k (i-k) i he
  have hh : (1/2:ℝ)^k * (1/2)^(i-k) = 1/2^i := by rw [← pow_add,he,div_pow,one_pow]
  have hm := (div_eq_iff (mass_pos p k (i-k)).ne').mpr e.symm
  rw [mul_pow,monomial]
  calc
    _ = (multiplicity p i k * (mass p (i-k) 0 / mass p 0 (i-k))) *
        (t^k*(1-t)^(i-k)) * ((1/2)^k * (1/2)^(i-k)) / mass p i 0 := by ring
    _ = _ := by rw [← hm,hh]; have := mass_pos p i 0;have := mass_pos p k (i-k);field_simp <;> ring

set_option maxHeartbeats 1000000 in
include b in
theorem half_angle (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (hc : Circular.{u,v} 𝕜 p) : HalfAngle 𝕜 E p := by
  intro x z r hx hz hr he i hi hj
  have hd : 2 ≤ Module.finrank 𝕜 E := by
    rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin];have := dim p;omega
  obtain ⟨w,hw,ho⟩ := perpendicular (𝕜 := 𝕜) hd hx
  let t := height 𝕜 x r
  have ht : t ∈ Set.Icc (0:ℝ) 1 := height_mem hx hr
  let A := (Real.sqrt t:𝕜)*ip z x
  let Z := fun v : fixer 𝕜 x => (Real.sqrt (1-t):𝕜) * ip z (v.val.val w)
  have hm : Continuous Z :=
    continuous_const.mul (continuous_const.inner ((eval_cont w).comp continuous_subtype_val))
  have hA : ‖A‖^2 = t*(1/2) := by
    unfold A
    rw [norm_mul,mul_pow,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht.1,
      norm_inner_symm]
    exact congrArg (t * ·) he
  have e := hc (fixer 𝕜 x) (uniform _) A Z hm (transverse ho z _) i hi hj
  have eZ (l : ℕ) : (∫ v, (‖Z v‖^2)^l ∂uniform (fixer 𝕜 x)) =
      (1-t)^l * ((1/2)^l * (mass p l 0 / mass p 0 l)) :=
    transverse_moment p b hn hx hw ho hz he (sub_nonneg.mpr ht.2) l
  simp_rw [hA,eZ] at e
  rw [← profile_eq hx hw ho (power_phase z i) hr,profile,Haar.average]
  have ev (v : fixer 𝕜 x) : height 𝕜 z (v.val.val (meridian 𝕜 x w t)) = ‖A + Z v‖^2 := by
    rw [height,meridian,map_add,map_smul,map_smul,show v.val.val x = x from v.property,
      inner_add_right,inner_smul_right,inner_smul_right]
  change (∫ v : fixer 𝕜 x, height 𝕜 z (v.val.val (meridian 𝕜 x w t)) ^ i ∂uniform _) / _ - 1 = _
  simp_rw [ev,e]
  exact combine p (normalization p) t i

end ProjectiveMomentLifting.HigherLift
