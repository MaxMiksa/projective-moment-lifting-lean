import ProjectiveMomentLifting.FreeCoordinates

/-! Measurability and phase invariance of the bounded detector. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

open Quotient ComplexConjugate
variable {K : Type*} [RCLike K]

section
variable {α : Type*} [MeasurableSpace α] {t z : α → ℝ}

lemma measurable_H : Measurable H := by
  unfold H
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (by fun_prop) (by fun_prop)

lemma measurable_payment (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun u => payment (t u) (z u)) := by
  unfold payment bonus
  apply Measurable.ite (measurableSet_eq_fun hz (ht.div_const _)) (by fun_prop)
  exact Measurable.ite (measurableSet_eq_fun hz ht.neg) (by fun_prop) measurable_const

lemma measurable_ordinary (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun u => ordinary (t u) (z u)) := by
  have hh : MeasurableSet {u | Hit (t u) (z u)} :=
    (measurableSet_eq_fun hz (ht.div_const 400)).union
      ((measurableSet_eq_fun hz ht.neg).union
        ((measurableSet_eq_fun hz (ht.div_const 400).neg).union (measurableSet_eq_fun hz ht)))
  unfold ordinary F
  apply Measurable.ite hh ((measurable_payment ht hz).sub (measurable_payment ht hz.neg))
  exact measurable_const.mul ((measurable_H.comp (hz.max measurable_const)).sub
    (measurable_H.comp (hz.neg.max measurable_const)))

lemma measurable_value (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun u => value (t u) (z u)) := by
  have s {v : α → ℝ} (hv : Measurable v) : MeasurableSet {u | Small (t u) (v u)} :=
    (measurableSet_eq_fun ht measurable_const).inter (measurableSet_eq_fun hv measurable_const)
  have l {v : α → ℝ} (hv : Measurable v) : MeasurableSet {u | Large (t u) (v u)} :=
    (measurableSet_eq_fun ht measurable_const).inter (measurableSet_eq_fun hv measurable_const)
  unfold value
  apply Measurable.ite (s hz) measurable_const
  apply Measurable.ite (s hz.neg) measurable_const
  apply Measurable.ite (l hz) measurable_const
  exact Measurable.ite (l hz.neg) measurable_const (measurable_ordinary ht hz)
end

theorem borel_detector (K : Type*) [RCLike K] :
    Finite.BorelRay (detector (K := K)) := by
  refine ⟨?_,⟨10,detector_bound⟩,fun u _ w hw => phase u w hw⟩
  letI : MeasurableSpace (Vec K 4) := borel _
  letI : BorelSpace (Vec K 4) := ⟨rfl⟩
  have a : Continuous (mass (K := K)) := by unfold mass; fun_prop
  have b : Continuous (cross (K := K)) := by
    unfold cross
    exact continuous_const.mul (RCLike.continuous_re.comp
      ((continuous_apply _).mul (continuous_star.comp (continuous_apply _))))
  exact measurable_value a.measurable b.measurable
