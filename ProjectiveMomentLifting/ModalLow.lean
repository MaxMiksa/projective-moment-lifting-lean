import ProjectiveMomentLifting.SpectralZonal

/-! Quartic cancellation by inversion of the sum of the identity and a rotation. -/
noncomputable section
namespace ProjectiveMomentLifting.JointBound
open Real MeasureTheory Haar
set_option maxHeartbeats 2000000

namespace Quartic

/-- A polynomial primitive for the sum of two consecutive rotated values.
The first two arguments rotate in the plane; the third is fixed. -/
def primitive (r s t : ℝ) :=
  (r^4/2 - 5*√3*r^3*s/12 + √3*r*s^3/12) +
  4*t*(r^3/2 + r^2*s*(-9/8+3*√3/8) + s^3*(-5/8+3*√3/8)) +
  6*t^2*(r^2/2 - √3*r*s/6) +
  4*t^3*(r/2+s*(-1+√3/2)) + t^4/2

theorem identity (r s t : ℝ) :
    primitive r s t + primitive ((√3*r+s)/2) ((√3*s-r)/2) t = (r+t)^4 := by
  have h₂ : (√3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h₃ : (√3:ℝ)^3 = 3*√3 := by rw [pow_succ,h₂]
  have h₄ : (√3:ℝ)^4 = 9 := by rw [show 4 = 2*2 by decide,pow_mul,h₂]; norm_num
  have h₅ : (√3:ℝ)^5 = 9*√3 := by rw [pow_succ,h₄]
  unfold primitive
  ring_nf
  simp only [h₂,h₃,h₄,h₅]
  ring

def lift (x y : Space) :=
  primitive (x 0*y 0 + x 1*y 1) (x 0*y 1 - x 1*y 0) (x 2*y 2)

theorem continuous (x : Space) : Continuous (lift x) := by
  unfold lift primitive
  fun_prop

theorem liftSum (x y : Space) :
    lift x y + lift x ((spin (π/6)).val y) = zonal x 2 y := by
  have e : zonal x 2 y = (x 0*y 0 + x 1*y 1 + x 2*y 2)^4 := by
    change (‖@inner ℝ Space _ x y‖^2)^2 = _
    rw [Real.norm_eq_abs,sq_abs,← dot_inner]
    unfold dot unpack
    ring
  rw [e,← identity]
  unfold lift
  congr 1
  rw [spin_apply,cos_pi_div_six,sin_pi_div_six]
  simp [point]
  congr 1 <;> ring

end Quartic

theorem fourthOrth {a x : Space} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    {F : ℝ × ℝ → ℝ} (h : Test F) :
    pairing a a (sphereTest h) (zonal x 2) = 0 := by
  have hg := Quartic.continuous x
  have hf := eval_continuous h.cont
  have hv := vanishing h ha hg (spin (π/6)) (fun _ hy => spinAlt h.alt hy)
  have hu : Continuous (fun y => Quartic.lift x ((spin (π/6)).val y)) :=
    hg.comp (spin (π/6)).val.continuous
  rw [diagEval]
  change (∫ y, evalTest F y * zonal x 2 y ∂sphere ℝ a) = 0
  simp_rw [← Quartic.liftSum, mul_comm (evalTest F _) _, add_mul]
  rw [integral_add (sphereInt a (hg.mul hf)) (sphereInt a (hu.mul hf)),hv,add_neg_cancel]

end ProjectiveMomentLifting.JointBound
