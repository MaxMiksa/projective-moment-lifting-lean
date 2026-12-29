import ProjectiveMomentLifting.CyclicSlots
import ProjectiveMomentLifting.RealAnchorProjection
import ProjectiveMomentLifting.RealTestHaar

/-! A symmetric probability density for a pair of complementary heights. -/
noncomputable section
namespace ProjectiveMomentLifting.Duo
open MeasureTheory Haar JointBound
set_option maxHeartbeats 1000000

open Set Cyclic

theorem continuous_slots : Continuous slots := by unfold slots; fun_prop

def pair (g : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, slots t * (g t + g (1-t) + g 0)

lemma weighted_integrable {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ t, |g t| ≤ C) :
    IntervalIntegrable (fun t => slots t*g t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h := continuous_slots.intervalIntegrable (μ := volume) 0 1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  simpa only [mul_comm] using h.bdd_mul hg.aestronglyMeasurable ⟨C,fun t => hb t⟩

theorem pair_eq {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ t, |g t| ≤ C) :
    pair g = 2*(∫ t in (0:ℝ)..1, slots t*g t) + g 0 := by
  have a := weighted_integrable hg hb
  have b := weighted_integrable (g := fun t => g (1-t))
    (hg.comp (measurable_const.sub measurable_id)) (fun t => hb _)
  have d := (continuous_slots.mul (continuous_const (y := g 0))).intervalIntegrable
    (μ := volume) 0 1
  have e : (∫ t in (0:ℝ)..1, slots t*g (1-t)) = ∫ t in (0:ℝ)..1, slots t*g t := by
    have l := intervalIntegral.integral_comp_sub_left (fun t => slots t*g t)
      (a := (0:ℝ)) (b := 1) 1
    simpa only [slots_symm,sub_self,sub_zero] using l
  unfold pair
  simp only [mul_add]
  rw [intervalIntegral.integral_add (a.add b) d,intervalIntegral.integral_add a b,
    intervalIntegral.integral_mul_const,slots_mass,e]
  ring

theorem pair_bound {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ t, |g t| ≤ C)
    (ht : Reflection.test g 0 1) : |pair g| ≤ 1 := by
  let v (t : ℝ) := g t + g (1-t) + g 0
  have h (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : |v t| ≤ 1 := by
    have l := ht [t,1-t] (by norm_num) (by simp [h.1,h.2]) (by simp)
    norm_num at l
    exact l
  have hv : Measurable v := (hg.add (hg.comp (measurable_const.sub measurable_id))).add
    measurable_const
  have hv' (t : ℝ) : |v t| ≤ 3*C := by
    unfold v
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hb t),abs_le.mp (hb (1-t)),abs_le.mp (hb 0)]
  have i := weighted_integrable hv hv'
  have j := continuous_slots.intervalIntegrable (μ := volume) 0 1
  have l := intervalIntegral.integral_mono_on zero_le_one j.neg i (fun t ht' => by
    have e := mul_le_mul_of_nonneg_left (abs_le.mp (h t ht')).1 (slots_pos ht').le
    simpa using e)
  have u := intervalIntegral.integral_mono_on zero_le_one i j (fun t ht' =>
    mul_le_of_le_one_right (slots_pos ht').le (abs_le.mp (h t ht')).2)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg,slots_mass] at l
  rw [slots_mass] at u
  exact abs_le.mpr ⟨l,u⟩
