import ProjectiveMomentLifting.RealTestMoment
noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1200000

def pair (a b : Space) (g f : Space → ℝ) :=
  ∫ U : Rot, g (U.val a) * f (U.val b) ∂uniform Rot

def power (x : Space) (n : ℕ) (y : Space) := height ℝ x y ^ n

theorem powerCont (x : Space) (n : ℕ) : Continuous (power x n) :=
  (height_cont x).pow n

theorem heightSym (x y : Space) : height ℝ x y = height ℝ y x := by
  unfold height; rw [real_inner_comm]

theorem fixerPower {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (n : ℕ) (x : Space) (hx : ‖x‖ = 1) :
    Haar.average ℝ a (power b n) x =
      (1-height ℝ a x)^n * Haar.average ℝ a (power b n) b := by
  have ph : Phase (power b n) ℝ := by
    intro c hc y
    simp [power,height,inner_smul_right,norm_mul,hc]
  rw [← profile_eq ha hb ho ph hx]
  unfold Haar.profile Haar.average
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  have hu : U.val.val a = a := U.property
  have ht := height_mem (𝕜 := ℝ) ha hx
  have hz := real_inner_comm a b
  simp [power,meridian,map_smul,hu,height,inner_add_right,inner_smul_right,
    show @inner ℝ Space _ b a = 0 from hz.trans ho,mul_pow]
  have e := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  simp [height] at e
  rw [e]
  exact Or.inl rfl

theorem averagePair (a b x : Space) (n : ℕ) {g : Space → ℝ} (hg : Continuous g) :
    pair a b g (power x n) =
      ∫ U : Rot, g (U.val a) * Haar.average ℝ a (power b n) ((U⁻¹).val x) ∂uniform Rot := by
  let k (U : Rot) := g (U.val a) * power x n (U.val b)
  have ck : Continuous k := (hg.comp (eval_cont a)).mul ((powerCont x n).comp (eval_cont b))
  have ci : Continuous (fun p : Rot × fixer ℝ a => k (p.1 * p.2.val⁻¹)) :=
    ck.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd).inv)
  have e := integral_integral_swap (μ := uniform Rot) (ν := uniform (fixer ℝ a))
    (f := fun U V => k (U * V.val⁻¹)) (compactInt ci)
  simp_rw [integral_mul_right_eq_self] at e
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at e
  refine e.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with U
  rw [Haar.average, ← integral_const_mul]
  have inv (y : Space) : (U⁻¹).val (U.val y) = y := by
    change (U⁻¹ * U).val y = y
    rw [inv_mul_cancel]; rfl
  apply integral_congr_ae
  filter_upwards with V
  have hv : (V.val⁻¹).val a = a := (V⁻¹).property
  change g (U.val ((V.val⁻¹).val a)) * power x n (U.val ((V.val⁻¹).val b)) = _
  rw [hv]
  congr 1
  unfold power
  rw [heightSym]
  unfold height
  rw [← unitary.inner_map_map U⁻¹,inv,← unitary.inner_map_map V.val]
  have eb : V.val.val ((V.val⁻¹).val b) = b := by
    change (V.val * V.val⁻¹).val b = b
    rw [mul_inv_cancel]; rfl
  rw [eb]

theorem powerPair {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (n : ℕ) (x : Space) (hx : ‖x‖ = 1)
    {g : Space → ℝ} (hg : Continuous g) :
    pair a b g (power x n) = Haar.average ℝ a (power b n) b *
      ∫ y, g y * (1-height ℝ x y)^n ∂sphere ℝ a := by
  rw [averagePair _ _ _ _ hg,sphere,integral_map (eval_cont a).measurable.aemeasurable
    (hg.mul ((continuous_const.sub (height_cont x)).pow n)).aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  have e : (U⁻¹).val (U.val a) = a := by
    change (U⁻¹ * U).val a = a
    rw [inv_mul_cancel]; rfl
  have he : height ℝ x (U.val a) = height ℝ a ((U⁻¹).val x) := by
    rw [heightSym]
    unfold height
    rw [← unitary.inner_map_map U⁻¹,e]
  rw [fixerPower ha hb ho n _ ((unitary.norm_map _ _).trans hx),he]
  ring

end ProjectiveMomentLifting.JointBound
