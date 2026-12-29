import ProjectiveMomentLifting.WeightedCounting

noncomputable section
namespace ProjectiveMomentLifting.Weighted
open MeasureTheory Real Set
set_option maxHeartbeats 1200000


local instance : IsProbabilityMeasure (Dirichlet.law flat) := Dirichlet.probability flatPos
local instance : IsProbabilityMeasure (Dirichlet.law tilted) := Dirichlet.probability tiltedPos

theorem coordinateFourth :
    (∫ p, p 0 ^ 2 ∂Dirichlet.law flat) = 1/5 := by
  rw [firstMarginal flat flatPos 0 (h := fun t => t^2) (by fun_prop)]
  norm_num [Dirichlet.total,Fin.sum_univ_three,flat]
  rw [Beta.second (by norm_num) (by norm_num)]
  norm_num

theorem crossMoment :
    (∫ p, edge p * p 0 ∂Dirichlet.law flat) = 2/(15*π) := by
  have h : Continuous (fun p : Triple => edge p * p 0) := by unfold edge; fun_prop
  rw [tilt (measurable_pi_apply 0) (cubeInt flatPos h) (cubeInt tiltedPos (continuous_apply 0)),
    firstMarginal tilted tiltedPos 0 (h := fun t => t) measurable_id]
  norm_num [Dirichlet.total,Fin.sum_univ_three,tilted,shapes,show (![1/2,1,1] : Fin 3 → ℝ) 2 = 1 from rfl]
  rw [Beta.mean (by norm_num) (by norm_num)]
  ring

def term (p : Triple) := 2 * (edge p * p 0) - (1/2) * (p 0 ^ 2)

theorem termInt :
    (∫ p, term p ∂Dirichlet.law flat) = 2 * (2/(15*π)) - (1/2) * (1/5) := by
  have h₁ : Integrable (fun p : Triple => 2 * (edge p * p 0)) (Dirichlet.law flat) :=
    cubeInt flatPos (by unfold edge; fun_prop)
  have h₂ : Integrable (fun p : Triple => (1/2) * (p 0 ^ 2)) (Dirichlet.law flat) :=
    cubeInt flatPos (by fun_prop)
  unfold term
  rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul,crossMoment,coordinateFourth]

theorem squareIdentity {p : Triple} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    S p ^ 2 = 1/2 + orbit term p := by
  rw [Fin.sum_univ_three] at hs
  have alg (x y z : ℝ) :
      (x*y+x*z+y*z)^2 = (x^2+y^2+z^2)^2/2 +
        (2*(y*z*x^2) - 1/2*(x^2)^2 +
         (2*(x*z*y^2) - 1/2*(y^2)^2) +
         (2*(y*x*z^2) - 1/2*(z^2)^2)) := by ring
  have e := alg √(p 0) √(p 1) √(p 2)
  rw [sq_sqrt (hp 0).le,sq_sqrt (hp 1).le,sq_sqrt (hp 2).le,hs,one_pow] at e
  exact e

theorem secondMoment :
    (∫ p, S p ^ 2 ∂Dirichlet.law flat) = 1/5 + 4/(5*π) := by
  have ht : Continuous term := by unfold term edge; fun_prop
  have ho : Continuous (orbit term) := by
    have hf (i : Fin 3) : Continuous (flip i) :=
      continuous_pi fun j => continuous_apply _
    exact (ht.add (ht.comp (hf 1))).add (ht.comp (hf 2))
  trans ∫ p, 1/2 + orbit term p ∂Dirichlet.law flat
  · apply integral_congr_ae
    filter_upwards [Dirichlet.support flatPos] with p hp
    exact squareIdentity hp.1 hp.2
  rw [integral_add (integrable_const _) (cubeInt flatPos ho),
    orbitIntegral ht.measurable (cubeInt flatPos ht),termInt,integral_const]
  simp
  ring

end ProjectiveMomentLifting.Weighted
