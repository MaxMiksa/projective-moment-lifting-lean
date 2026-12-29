import ProjectiveMomentLifting.PlaneMomentsFourth
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "ip" => @inner 𝕜 E _

theorem power_derivative {g : ℝ → E} {v : E} (x : E) (t : ℝ)
    (h : HasDerivAt (fun s => ip x (g s)) ((Real.pi/2) • ip x v) t) (i : ℕ) :
    HasDerivAt (fun s => height 𝕜 x (g s) ^ i)
      ((Real.pi/2)*(2*i) * slope 𝕜 i (g t) v x) t := by
  have he := (HasDerivAt.norm_sq (F := 𝕜) h).pow i
  rw [real_inner_smul_right,show @inner ℝ 𝕜 _ (ip x (g t)) (ip x v) = RCLike.re (conj (ip x (g t)) * ip x v) by
    rw [mul_comm]; rfl,← pow_mul] at he
  unfold height slope
  convert he using 1
  ring

def angleLaw : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)

instance angle_prob : IsProbabilityMeasure angleLaw := by
  constructor
  simp [angleLaw]

theorem arc {g v : ℝ → E} (hg : Continuous g) (hv : Continuous v)
    (h : ∀ x t, HasDerivAt (fun s => ip x (g s)) ((Real.pi/2) • ip x (v t)) t)
    (i : ℕ) (x : E) :
    height 𝕜 x (g 0) ^ i - height 𝕜 x (g 1) ^ i =
      -(Real.pi/2)*(2*i) * ∫ t, slope 𝕜 i (g t) (v t) x ∂angleLaw := by
  have hS : Continuous (fun t => slope 𝕜 i (g t) (v t) x) :=
    ((continuous_const.inner hg).norm.pow _).mul
      (RCLike.continuous_re.comp ((continuous_const.inner hg).star.mul
        (continuous_const.inner hv)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1)
    (fun t _ => power_derivative x t (h x t) i)
    ((continuous_const.mul hS).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_const_mul] at he
  unfold angleLaw
  linarith

end ProjectiveMomentLifting.PlaneMoments
