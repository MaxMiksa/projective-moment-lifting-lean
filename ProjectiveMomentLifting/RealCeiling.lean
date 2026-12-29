import ProjectiveMomentLifting.ContinuousGap
import ProjectiveMomentLifting.SpectralPolynomial
import ProjectiveMomentLifting.RealTestSymmetry
import ProjectiveMomentLifting.GramIdentity
import ProjectiveMomentLifting.TrineDual

/-! Real three-dimensional transport. The finite harmonic expansion and
uniform approximation give the spectral estimate directly. -/
noncomputable section
namespace ProjectiveMomentLifting.JointBound
open RealIntegral

theorem energy {F : ℝ × ℝ → ℝ} (h : Test F) :
    avg (fun p => transverse F (chart p)^2) ≤ 8/9 := by
  let v := EuclideanSpace.basisFun (Fin 3) ℝ
  have ha := v.norm_eq_one 0
  have hb := v.norm_eq_one 1
  have ho := v.orthonormal.2 (show (0:Fin 3) ≠ 1 by decide)
  exact chartEnergy ha hb ho h (polynomialBound ha hb ho h)

theorem realTestBound {F : ℝ × ℝ → ℝ} (h : Test F) :
    2 * F (0,0) < 23445009/3906250 := by
  have hf := h.cont
  have hg : Continuous (axis F) := by unfold axis; fun_prop
  have hF : Continuous (compCol F) := by unfold compCol; fun_prop
  have ht : Continuous (transverse F) := by unfold transverse; fun_prop
  have c := polarCorrelation polarLaw radialIdentity ht h.alt (energy h)
  have b := pure hg (pureFrame h.frame h.alt) (fun t h' => uniformBound (testLists F h t h'))
  have j := joint hg hF (fun _ t _ s => (abs_le.mp (frameValues h.frame t s)).2)
  change -(943/1000)*(123/1000000) ≤ avg (fun p => sample (compCol F) p * raw p) at c
  rw [show axis F 1 = F (0,0) by simp [axis]] at b
  unfold A at b j
  linarith

theorem dualBridge : TrineBounds.projectiveCost ℝ ≤ dualCost := by
  have hz : ((0:ℝ) : EReal) ≤ dualCost := by
    apply le_sSup
    refine ⟨fun _ => 0,⟨continuous_const,?_,?_⟩,by simp⟩
    · intro x y z _
      simp [value]
    · intro t _ r _ i
      simp [transverse]
  by_contra! h
  obtain ⟨B,hl,hu⟩ := EReal.lt_iff_exists_real_btwn.mp h
  apply not_le_of_gt hu
  apply TrineDual.transport (EReal.coe_lt_coe_iff.mp (hz.trans_lt hl))
  intro g hc he hb
  obtain ⟨F,hF,eq⟩ := symmetrize g hc he hb
  rw [← eq]
  apply EReal.coe_le_coe_iff.mp
  exact le_trans (show ((2*F (0,0) : ℝ) : EReal) ≤ dualCost from
    le_sSup ⟨F,hF,rfl⟩) hl.le

theorem real_ceiling :
    TrineBounds.projectiveCost ℝ < ((6001923/1000000:ℝ) : EReal) := by
  refine lt_of_le_of_lt (dualBridge.trans ?_) (EReal.coe_lt_coe_iff.mpr rounded)
  apply sSup_le
  rintro _ ⟨F,h,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (realTestBound h).le

end ProjectiveMomentLifting.JointBound
