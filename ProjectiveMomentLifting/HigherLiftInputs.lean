import ProjectiveMomentLifting.HigherLiftFrames
import ProjectiveMomentLifting.HigherLiftHalf

/-! Assembly of the two-plane estimate. Only a scalar angular moment
and a fourth moment of the centered power are needed. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open PlaneBudget PlaneMoments
open scoped ComplexConjugate

def Fourth (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (p : Plan) :=
  ∀ μ : Measure E, IsProbabilityMeasure μ → (∀ᵐ r ∂μ, ‖r‖ = 1) →
    (∀ y : E, ‖y‖ = 1 → (p.d:ℝ)*(∫ r, height 𝕜 r y ∂μ) = 1) →
    ∀ x : E, ‖x‖ = 1 → ∀ i, 2 ≤ i → i ≤ p.j →
    (p.d:ℝ)^2 * (∫ y, wave 𝕜 p μ i 0 y ^ 4 ∂sphere 𝕜 x) ≤ (5*(i:ℝ)*8^i)^4

variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

set_option maxHeartbeats 1200000 in
include b in
theorem correlation (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (h₄ : Fourth 𝕜 E p) (h₂ : HalfAngle 𝕜 E p) : Correlation 𝕜 E p := by
  rintro a w ha hw ho μ hμ hs hi f hf hp ⟨C,hc⟩ B hB hr i hlow hup
  let m := p.d / 2
  let r := p.d % 2
  have hd : p.d = m+m+r := by unfold m r;omega
  have hj : r ≤ m := by have := dim p;unfold r m;omega
  let j : Fin m := ⟨0,by have := dim p;unfold m;omega⟩
  let e : Fin p.d ≃ Index m r := Fintype.equivOfCardEq (by simp [hd])
  let c := b.reindex e
  let x := c (left j)
  let z := c (rightCol j)
  have hx : ‖x‖ = 1 := c.norm_eq_one _
  have hz : ‖z‖ = 1 := c.norm_eq_one _
  have hxz : ip x z = 0 := c.orthonormal.2 (by simp [PlaneBudget.left,rightCol])
  let q : 𝕜 := (Real.sqrt (1/2) : ℝ)
  have hq' : conj q = q := by simp [q]
  have hq : conj q * q * 2 = 1 := by
    rw [hq',← sq]
    unfold q
    rw [← RCLike.ofReal_pow,Real.sq_sqrt (by norm_num)]
    have he := congrArg (fun t : ℝ => (t:𝕜)) (show (1/2:ℝ)*2=1 by norm_num)
    simpa only [RCLike.ofReal_mul,RCLike.ofReal_one, RCLike.ofReal_ofNat] using he
  have hq2 : ‖q‖^2 = 1/2 := by simp [q,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  have ht := (PlaneBudget.orthogonal hq c.orthonormal (fun _ => true)).1
  have hplus : ‖q • (x+z)‖ = 1 := ht (left j)
  have hminus : ‖q • (x-z)‖ = 1 := ht (rightCol j)
  have h₁ : height 𝕜 x (q • (x+z)) = 1/2 := by
    simp [height,inner_smul_right,inner_add_right,hxz,inner_self_eq_norm_sq_to_K,hx,hq2]
  have h₃ : height 𝕜 x (q • (x-z)) = 1/2 := by
    simp [height,inner_smul_right,inner_sub_right,hxz,inner_self_eq_norm_sq_to_K,hx,hq2]
  let g := shift p (1/(p.n:ℝ)) (test 𝕜 a w μ f) (∫ y, f y ∂sphere 𝕜 a)
  have diag (k l) : pairing 𝕜 x x f (wave 𝕜 p μ k l) = g k l :=
    diagonal p b hn ha hw ho hs hf hp hc hx k l
  refine PlaneBudget.defect_bound p c j hd hj hq hq' hf hc hr (wave_meas p μ i 0)
    (wave_bound p hs i 0) hlow (h₄ μ hμ hs hi x hx i hlow hup) (g := g) ?_
  refine ⟨diag i 0,(perpendicular_pairing p b hn hx hz hxz hs hf hc i).trans (diag 0 i),?_,?_⟩
  · exact (half_pairing p h₂ hx hplus h₁ hs hf hc hlow hup).trans
      (congrArg (mix i) (funext fun k => funext fun l => diag k l))
  · exact (half_pairing p h₂ hx hminus h₃ hs hf hc hlow hup).trans
      (congrArg (mix i) (funext fun k => funext fun l => diag k l))

open Simplex Filter Asymptotics
open scoped Topology

def Moments (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :=
  ∀ p : Plan, p.n = n →
    letI := borel (plane 𝕜 p.d)
    letI : BorelSpace (plane 𝕜 p.d) := ⟨rfl⟩
    Fourth 𝕜 (plane 𝕜 p.d) p ∧ HalfAngle 𝕜 (plane 𝕜 p.d) p

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem planes {n : ℕ} (hn : GammaRatio.shape 𝕜 = 1/(n:ℝ))
    (h : Moments 𝕜 n) : PlaneEstimates 𝕜 n := by
  intro p he
  letI := borel (plane 𝕜 p.d)
  letI : BorelSpace (plane 𝕜 p.d) := ⟨rfl⟩
  exact correlation p (Simplex.basis 𝕜 p.d) (by rw [he];exact hn) (h p he).1 (h p he).2

theorem real_limit (h : Moments ℝ 2) :
    (fun d => Growth.coefficient ℝ d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ)/Real.log d) ∧
    Tendsto (fun d => Growth.coefficient ℝ d / (d:ℝ)) atTop (𝓝 2) :=
  real_asymptotic (planes Dirichlet.real_shape h)

theorem complex_limit (h : Moments ℂ 1) :
    (fun d => Growth.coefficient ℂ d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ)/Real.log d) ∧
    Tendsto (fun d => Growth.coefficient ℂ d / (d:ℝ)) atTop (𝓝 2) :=
  complex_asymptotic (planes Dirichlet.complex_shape h)

end ProjectiveMomentLifting.HigherLift
