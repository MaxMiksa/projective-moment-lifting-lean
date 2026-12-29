import ProjectiveMomentLifting.FreeFrames
import ProjectiveMomentLifting.FreeBorel
import ProjectiveMomentLifting.ComplexSeeds

/-! A strict lower bound for the four-dimensional Borel quotient. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

open Quotient ComplexConjugate
variable {K : Type*} [RCLike K]

open Finite

theorem distance (K : Type*) [RCLike K] :
    40104261/20052005 ≤ sInf (Errors (detector (K := K))) := by
  have hn : (Errors (detector (K := K))).Nonempty := by
    refine ⟨10,0,?_,?_⟩
    · intro i j
      simp
    · intro u hu
      simpa [Q] using detector_bound u hu
  apply le_csInf hn
  rintro R ⟨A,_,h⟩
  exact distance_lower A h

theorem attained_ratio (K : Type*) [RCLike K] :
    sInf (Errors (detector (K := K))) ∈ ratios K 4 := by
  refine ⟨detector,borel_detector K,?_,?_⟩ <;> rw [(radius K).csInf_eq] <;> simp

theorem quotient_lower (hb : BddAbove (ratios K 4)) :
    40104261/20052005 ≤ Cquot K 4 :=
  (distance K).trans (le_csSup hb (attained_ratio K))

theorem real_lower : 40104261/20052005 ≤ Cquot ℝ 4 :=
  quotient_lower (Intervals.bounded
    ((show (3:ℝ)/2 ≤ 2 by norm_num).trans (Intervals.real_interval (d := 4) le_rfl).1))

theorem complex_lower : 40104261/20052005 ≤ Cquot ℂ 4 :=
  quotient_lower (Intervals.bounded
    ((show (3:ℝ)/2 ≤ 2 by norm_num).trans (ComplexSeeds.complex_interval (d := 4) le_rfl).1))

theorem strict_gap :
    2 + 1/80000 < Cquot ℝ 4 ∧ 2 + 1/80000 < Cquot ℂ 4 := by
  have h : (2:ℝ) + 1/80000 < 40104261/20052005 := by norm_num
  exact ⟨h.trans_le real_lower,h.trans_le complex_lower⟩
