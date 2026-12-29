import ProjectiveMomentLifting.PlaneMomentsWave

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "ip" => @inner 𝕜 E _

variable (𝕜) in
def position (u w : E) (t : ℝ) :=
  (Real.cos (t*(Real.pi/2)) : 𝕜) • u + (Real.sin (t*(Real.pi/2)) : 𝕜) • w

variable (𝕜) in
def tangent (u w : E) (t : ℝ) :=
  (Real.cos (t*(Real.pi/2)) : 𝕜) • w - (Real.sin (t*(Real.pi/2)) : 𝕜) • u

theorem position_deriv (u w x : E) (t : ℝ) :
    HasDerivAt (fun s => ip x (position 𝕜 u w s))
      ((Real.pi/2) • ip x (tangent 𝕜 u w t)) t := by
  have h := (hasDerivAt_id' t).mul_const (Real.pi/2)
  have ht := (h.cos.smul_const (ip x u)).add (h.sin.smul_const (ip x w))
  simp only [position,tangent,inner_add_right,inner_sub_right,inner_smul_right,
    RCLike.real_smul_eq_coe_mul] at ht ⊢
  convert ht using 1
  push_cast
  ring

variable (𝕜) in
theorem position_cont (u w : E) : Continuous (position 𝕜 u w) := by
  unfold position
  fun_prop

variable (𝕜) in
theorem tangent_cont (u w : E) : Continuous (tangent 𝕜 u w) := by
  unfold tangent
  fun_prop

variable (𝕜) in
theorem endpoints_position (u w : E) :
    position 𝕜 u w 0 = u ∧ position 𝕜 u w 1 = w := by
  simp [position]

end ProjectiveMomentLifting.PlaneMoments
