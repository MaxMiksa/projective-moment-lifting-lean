import ProjectiveMomentLifting.CyclicTransfer
import ProjectiveMomentLifting.CyclicProjective

/-! Linear testing of continuous vector-valued densities on the rotation group. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000

abbrev Wave := C(Rot,Samples)
def Good (F : Rot → Samples) := ∀ i, Integrable (fun U => F U i) (uniform Rot)

theorem op_cont (W : Wave) (i : Fin 12) : Continuous fun U => operator (W U) i := by
  simp only [matrix_action]
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp W.continuous)

theorem good_cont (W : Wave) : Good W := fun i =>
  compactInt ((continuous_apply i).comp W.continuous)

variable {F : Rot → Samples}

theorem good_mul (hf : Good F) (W : Wave) (i : Fin 12) :
    Integrable (fun U => F U i * operator (W U) i) (uniform Rot) := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image (op_cont W i).norm.continuousOn
  refine ((hf i).norm.mul_const C).mono'
    ((hf i).aestronglyMeasurable.mul (op_cont W i).aestronglyMeasurable) ?_
  filter_upwards with U
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (mem_univ U))) (norm_nonneg _)

def readout (F : Rot → Samples) (hf : Good F) : Wave →ₗ[ℝ] ℝ where
  toFun W := (∑ i, ∫ U, F U i * operator (W U) i ∂uniform Rot)/12
  map_add' W V := by
    have h (U : Rot) (i : Fin 12) : operator ((W+V) U) i = operator (W U) i + operator (V U) i := by
      simp only [matrix_action,ContinuousMap.add_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    simp only [h,mul_add,integral_add (good_mul hf W _) (good_mul hf V _),
      Finset.sum_add_distrib,add_div]
  map_smul' a W := by
    have h (U : Rot) (i : Fin 12) : F U i * operator ((a • W) U) i =
        a * (F U i * operator (W U) i) := by
      simp only [matrix_action,ContinuousMap.smul_apply,Pi.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h,integral_const_mul,← Finset.mul_sum,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

theorem read_eq (hf : Good F) (W : Wave) :
    readout F hf W = ∫ U, form (F U) (W U) ∂uniform Rot := by
  simp_rw [← pairing]
  rw [integral_div,integral_finset_sum _ (fun i _ => good_mul hf W i)]
  rfl

theorem symmetry (W V : Wave) : readout W (good_cont W) V = readout V (good_cont V) W := by
  rw [read_eq,read_eq]
  apply integral_congr_ae
  filter_upwards with U
  unfold form
  ring

def gramForm : Wave →ₗ[ℝ] Wave →ₗ[ℝ] ℝ where
  toFun W := readout W (good_cont W)
  map_add' W V := by
    apply LinearMap.ext
    intro z
    exact (symmetry _ _).trans ((map_add (readout z (good_cont z)) W V).trans
      (congrArg₂ (·+·) (symmetry z W) (symmetry z V)))
  map_smul' a W := by
    apply LinearMap.ext
    intro z
    exact (symmetry _ _).trans ((map_smul (readout z (good_cont z)) a W).trans
      (congrArg (a • ·) (symmetry z W)))

theorem gram_pos (W : Wave) : 0 ≤ gramForm W W := by
  change 0 ≤ readout W (good_cont W) W
  rw [read_eq]
  exact integral_nonneg fun _ => form_nonneg _

theorem gram_symm (W V : Wave) : gramForm W V = gramForm V W := symmetry W V

theorem read_le (hf : Good F) (hb : ∀ U i, |F U i| ≤ 1) (W : Wave) :
    |readout F hf W| ≤ Real.sqrt (gramForm W W) := by
  have e (s t : Samples) : action t s = form s t := by simp [action,← pairing,mul_comm]
  have hi : Integrable (fun U => variation (W U)) (uniform Rot) :=
    compactInt ((continuous_finset_sum _ fun i _ => (op_cont W i).abs).div_const _)
  have hh : Integrable (fun U => form (W U) (W U)) (uniform Rot) := by
    simp_rw [← pairing]
    exact (integrable_finset_sum _ (fun i _ => good_mul (good_cont W) W i)).div_const _
  have hm : Integrable (fun U => action (W U) (F U)) (uniform Rot) := by
    simp_rw [e,← pairing]
    exact (integrable_finset_sum _ (fun i _ => good_mul hf W i)).div_const _
  have ht := action_integral_le W F (Filter.Eventually.of_forall hb) hi hh hm.aestronglyMeasurable
  simp only [e,mul_one,← read_eq hf,← read_eq (good_cont W)] at ht
  exact ht

end ProjectiveMomentLifting.Cyclic
