import ProjectiveMomentLifting.DuoSlots

/-! Change of density between complementary heights and the spherical marginal. -/
noncomputable section
namespace ProjectiveMomentLifting.Duo
open MeasureTheory Haar JointBound
set_option maxHeartbeats 1000000

open Cyclic Set Real

def weight (t : ℝ) := 8*√t*slots t

lemma weight_cont : Continuous weight :=
  (continuous_const.mul continuous_sqrt).mul continuous_slots

lemma weight_eq {t : ℝ} (ht : 0 ≤ t) :
    weight t = density (√t) + 3 + (15/2*t-3/2) := by
  rw [radial_identity,sq_sqrt ht,weight]
  ring

theorem weighted_beta (g : ℝ → ℝ) :
    (∫ t, weight t*g t ∂Beta.law (1/2) 1) =
      4 * ∫ t in (0:ℝ)..1, slots t*g t := by
  rw [Beta.integral_law (by norm_num) zero_lt_one,Exceptional.normalization,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Beta.weight,show (1/2:ℝ)-1 = -(1/2) by ring,sub_self,rpow_zero,mul_one,
    rpow_neg ht.1.le,← sqrt_eq_rpow,weight]
  have h := (sqrt_pos.mpr ht.1).ne'
  field_simp
  ring

variable {x w : Space} {f : Space → ℝ} {C : ℝ}

theorem sphere_identity (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : @inner ℝ Space _ x w = 0)
    (hf : Measurable f) (hp : Phase f ℝ) (hb : ∀ y, |f y| ≤ C) :
    (∫ y, f y * (density (√(height ℝ x y)) + 3 + (15/2*height ℝ x y-3/2)) ∂sphere ℝ x) =
      4 * ∫ t in (0:ℝ)..1, slots t * Haar.profile ℝ x w f t := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    weight_cont.abs.continuousOn
  have d := disintegrate hx hw ho hx hp hf hb weight_cont.measurable
    (fun t ht => hB (mem_image_of_mem _ ht))
  obtain ⟨a,ha⟩ := Positive.basis_through (𝕜 := ℝ) (by simp [Space]) (0 : Fin 3) hx
  have q := Dirichlet.sphere_marginal a hx (by simp) 0
  rw [ha,Dirichlet.real_shape,Beta.base,Fintype.card_fin] at q
  norm_num at q
  rw [q,weighted_beta] at d
  refine Eq.trans ?_ d.symm
  apply integral_congr_ae
  filter_upwards with y
  rw [weight_eq (show 0 ≤ height ℝ x y from sq_nonneg _),mul_comm]

theorem pair_identity (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : @inner ℝ Space _ x w = 0)
    (hf : Measurable f) (hp : Phase f ℝ) (hb : ∀ y, |f y| ≤ C) :
    pair (Haar.profile ℝ x w f) = Haar.profile ℝ x w f 0 +
      (∫ y, f y * (density (√(height ℝ x y)) + 3 + (15/2*height ℝ x y-3/2)) ∂sphere ℝ x)/2 := by
  rw [sphere_identity hx hw ho hf hp hb,pair_eq (profile_measurable x w hf)
    (profile_bound x w hb)]
  ring
