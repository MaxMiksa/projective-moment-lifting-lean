import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import ProjectiveMomentLifting.Budget
open scoped InnerProductSpace ComplexConjugate
open Module Submodule
namespace ProjectiveMomentLifting.Axis
noncomputable section
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

def value (T : E →L[𝕜] E) (x : E) := RCLike.re ⟪x,T x⟫_𝕜

def mixed (T : E →L[𝕜] E) (e y : E) : ℝ :=
  (RCLike.re ⟪e,T y⟫_𝕜 + RCLike.re ⟪y,T e⟫_𝕜) / 2

theorem mixed_add (T : E →L[𝕜] E) (e y z : E) :
    mixed T e (y + z) = mixed T e y + mixed T e z := by
  simp only [mixed, map_add, inner_add_right, inner_add_left]
  ring

theorem mixed_scale (T : E →L[𝕜] E) (e y : E) (r : ℝ) :
    mixed T e ((r : 𝕜) • y) = r * mixed T e y := by
  simp only [mixed, map_smul, inner_smul_right, inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul]
  ring

theorem value_add (T : E →L[𝕜] E) (e y : E) (a : 𝕜) :
    value T (a • e + y) =
      ‖a‖ ^ 2 * value T e + value T y + 2 * mixed T e (conj a • y) := by
  simp only [value, mixed, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]
  rw [mul_add, map_add, ← mul_assoc, mul_comm a (star a), ← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul]
  ring

theorem value_diff (T : E →L[𝕜] E) (e y : E) :
    value T (e + y) - value T (e + -y) = 4 * mixed T e y := by
  simp only [value, mixed, map_add, map_neg, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right]
  ring

def mixedLinear (T : E →L[𝕜] E) (e : E) (Y : Submodule 𝕜 E)
    [InnerProductSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] : Y →ₗ[ℝ] ℝ where
  toFun y := mixed T e y
  map_add' y z := mixed_add T e y z
  map_smul' r y := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact mixed_scale T e y r

end
end ProjectiveMomentLifting.Axis
