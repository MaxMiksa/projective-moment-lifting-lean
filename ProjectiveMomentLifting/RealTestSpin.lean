import ProjectiveMomentLifting.RealTestHaar

noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound
open Haar
set_option maxHeartbeats 1200000

def spinMap (t : ℝ) : Space →ₗ[ℝ] Space where
  toFun x := point (cos t*x 0 + sin t*x 1) (cos t*x 1 - sin t*x 0) (x 2)
  map_add' x y := by ext i; fin_cases i <;> simp [point] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [point] <;> ring

theorem spinInner (t : ℝ) (x y : Space) :
    @inner ℝ Space _ (spinMap t x) (spinMap t y) = @inner ℝ Space _ x y := by
  rw [← dot_inner, ← dot_inner]
  simp [dot, unpack, spinMap, point]
  linear_combination (x 0 * y 0 + x 1 * y 1) * sin_sq_add_cos_sq t

def spin (t : ℝ) : Rot :=
  let f := (spinMap t).isometryOfInner (spinInner t)
  unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.ofSurjective f
    (LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective))

theorem spin_apply (t : ℝ) (x : Space) :
    (spin t).val x = point (cos t*x 0 + sin t*x 1) (cos t*x 1 - sin t*x 0) (x 2) := rfl

theorem spin_add (a b : ℝ) (x : Space) :
    (spin (a+b)).val x = (spin a).val ((spin b).val x) := by
  ext i
  fin_cases i <;> simp [spin_apply, point, cos_add, sin_add] <;> ring

theorem angleRep (a b s : ℝ) (hs : 0 ≤ s) (he : a^2 + b^2 = s^2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ a = s * sin θ ∧ b = s * cos θ := by
  by_cases h : s = 0
  · subst s
    exact ⟨0,le_rfl,by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a]⟩
  have sp := lt_of_le_of_ne hs (Ne.symm h)
  let t := arccos (b/s)
  have ct : b = s*cos t := by
    rw [show cos t = b/s from Real.cos_arccos
      ((le_div_iff₀ sp).mpr (by nlinarith [sq_nonneg a]))
      ((div_le_iff₀ sp).mpr (by nlinarith [sq_nonneg a]))]
    field_simp
  have st : a^2 = (s*sin t)^2 := by
    rw [ct] at he
    linear_combination he - s^2 * sin_sq_add_cos_sq t
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp st with h'|h'
  · exact ⟨t,arccos_nonneg _,h',ct⟩
  · refine ⟨2*π-t, by unfold t; linarith [arccos_le_pi (b/s),pi_pos],?_,?_⟩
    · rw [sin_two_pi_sub,mul_neg,h']
    · rw [cos_two_pi_sub,ct]

theorem spinAlt {F : ℝ × ℝ → ℝ} (h : Alternates (transverse F))
    {x : Space} (hx : ‖x‖ = 1) :
    evalTest F ((spin (π/6)).val x) = -evalTest F x := by
  have he := (unit_point x).mp hx
  let s := √(1 - x 2 ^2)
  obtain ⟨a,ha,hx0,hx1⟩ := angleRep (x 0) (x 1) s (sqrt_nonneg _) (by
    unfold s; rw [Real.sq_sqrt (by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)] : 0 ≤ 1-x 2^2)]
    linarith)
  have hp : 0 < π/6 := by positivity
  let i := ⌊a/(π/6)⌋₊
  let t := a - i*(π/6)
  have ht : t ∈ Icc 0 (π/6) := by
    have h1 := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ha hp.le))
    have h2 := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (a/(π/6)))
    unfold t i
    constructor <;> linarith
  have hr : |x 2| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr
    (by constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)])⟩
  have e := h t ht |x 2| hr i
  simp only [transverse,polar,Nat.cast_add,Nat.cast_one,
    show t + (i+1:ℝ)*(π/6) = a+π/6 by unfold t; ring,
    show t + i*(π/6) = a by unfold t; ring, sq_abs, mul_pow,cos_add] at e
  rw [spin_apply]
  change F ((cos (π/6)*x 1 - sin (π/6)*x 0)^2,x 2^2) = - F (x 1^2,x 2^2)
  rw [hx0,hx1]
  convert e using 3 <;> unfold s <;> ring

end ProjectiveMomentLifting.JointBound
