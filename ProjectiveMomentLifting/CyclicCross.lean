import ProjectiveMomentLifting.CyclicNorm
import ProjectiveMomentLifting.CyclicAction

noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 1800000
variable {x w z : Space}

theorem inner_leg {a : Space} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (p : List ℤ) {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32) :
    (∫ y, axial x p y * axial z (leg k) y ∂sphere ℝ a) =
      zonal k (height ℝ z x) * ip (fun t => ev t p) (fun t => ev t (leg k)) := by
  obtain ⟨w,hw,ho⟩ := perpendicular hx
  have e := halfDisintegrate ha hx hw ho (axial_cont z (leg k))
    (axial_phase z (leg k)) (continuous_ev p)
  refine e.symm.trans ?_
  rw [ip, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  dsimp only
  rw [profile_leg hx hw ho hz k hk hu _ ⟨sq_nonneg _, by nlinarith [hr.1,hr.2]⟩]
  ring

def harmonic (x : Space) (k : ℕ) (y : Space) := zonal k (height ℝ x y)

theorem harmonic_cont (x : Space) (k : ℕ) : Continuous (harmonic x k) :=
  (axial_cont x (leg k)).div_const _

theorem harmonic_action {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ‖x‖ = 1) {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32) {g : Space → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ U : Rot, |g (U.val a)| ≤ B) :
    pair a b g (harmonic x k) = zonal k (height ℝ b a) *
      ∫ y, g y * harmonic x k y ∂sphere ℝ a := by
  have h := congrArg (fun r : ℝ => r / 4^k) (latitude_action ha hb hx k hk hu hg hB)
  simp only [pair,harmonic,zonal,axial,mul_div_assoc',integral_div] at h ⊢
  exact h

theorem mixed_norm {a : Space} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    {k j : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32) (hj : j ≤ 32) :
    (∫ y, harmonic x j y * harmonic z k y ∂sphere ℝ a) =
      if j = k then zonal k (height ℝ z x)/(4*(k:ℝ)+1) else 0 := by
  have e : (∫ y, harmonic x j y * harmonic z k y ∂sphere ℝ a) =
      (∫ y, axial x (leg j) y * axial z (leg k) y ∂sphere ℝ a) / (4^j*4^k) := by
    simp only [harmonic,zonal,axial,div_mul_div_comm,integral_div]
  rw [e, inner_leg ha hx hz _ hk hu]
  split
  · rename_i h
    subst j
    rw [leg_norm k hu, two_mul, pow_add]
    field_simp
    ring
  · rename_i h
    rcases lt_or_gt_of_ne h with h'|h'
    · rw [ip_sym, leg_orthogonal hu h', mul_zero, zero_div]
    · rw [leg_orthogonal hj h', mul_zero, zero_div]

theorem mixed_pair {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    {k j : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32) (hj : j ≤ 32) :
    pair a b (harmonic x j) (harmonic z k) =
      zonal k (height ℝ b a) *
        (if j = k then zonal k (height ℝ z x)/(4*(k:ℝ)+1) else 0) := by
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image
    (((harmonic_cont x j).comp (eval_cont (𝕜 := ℝ) a)).abs.continuousOn)
  have h (U : Rot) : |harmonic x j (U.val a)| ≤ B :=
    hB (mem_image_of_mem _ (mem_univ U))
  rw [harmonic_action ha hb hz hk hu (harmonic_cont x j).measurable h,
    mixed_norm ha hx hz hk hu hj]

end ProjectiveMomentLifting.Cyclic
