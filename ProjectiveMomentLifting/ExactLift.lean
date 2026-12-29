import ProjectiveMomentLifting.PhaseLift

noncomputable section
open MeasureTheory Finset ComplexConjugate
open scoped ENNReal
namespace ProjectiveMomentLifting.ExactLift
open PhaseLift
open Triangles DimensionBounds TrineBounds Quotient Slopes

/-- A positive combination of basis laws with prescribed total mass and
counting marginal. -/
def Supply (n : ℕ) (ρ : Measure MatrixSpace) : Prop :=
  ∃ μ : Measure (Bases ℂ), μ Set.univ = n ∧ marginal μ = ρ

theorem marginal_add (μ ν : Measure (Bases ℂ)) :
    marginal (μ + ν) = marginal μ + marginal ν := by
  simp only [marginal, Measure.map_add _ _ (coordinate_measurable _), sum_add_distrib]

theorem marginal_scale (c : ℝ≥0∞) (μ : Measure (Bases ℂ)) :
    marginal (c • μ) = c • marginal μ := by
  simp only [marginal, Measure.map_smul, Finset.smul_sum]

theorem Supply.add {n m : ℕ} {ρ σ : Measure MatrixSpace}
    (h : Supply n ρ) (k : Supply m σ) : Supply (n+m) (ρ+σ) := by
  obtain ⟨μ,hμ,eμ⟩ := h
  obtain ⟨ν,hν,eν⟩ := k
  refine ⟨μ+ν,?_,?_⟩
  · rw [Measure.add_apply,hμ,hν,Nat.cast_add]
  · rw [marginal_add,eμ,eν]

private def representative (a : Column) : Row := by
  classical
  exact if a = axis east 1 then a0 else if a = axis south 1 then a1 else
    if a = axis north 1 then a2 else if a = opposite east 1 then b0 else
    if a = opposite south 1 then b1 else if a = opposite north 1 then b2 else
    if h : Valid a then Classical.choose (realize h) else (0,0)

private theorem rep_spec {a : Column} (ha : Valid a) : column (representative a) = a := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := standard_columns
  unfold representative
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  · exact e₁.trans h₁.symm
  · exact e₂.trans h₂.symm
  · exact e₃.trans h₃.symm
  · exact e₄.trans h₄.symm
  · exact e₅.trans h₅.symm
  · exact e₆.trans h₆.symm
  · exact Classical.choose_spec (realize ha)


def law (a : Column) := kernel (representative a)

theorem supply_frame {a b c : Column} (h : Balanced a b c) :
    Supply 1 (law a + law b + law c) := by
  have hf : Frame univ ![representative a,representative b,representative c] :=
    balanced_frame (by
      rw [rep_spec h.1,rep_spec h.2.1,rep_spec h.2.2.1]
      exact h)
  obtain ⟨μ,hμ,eμ⟩ := frame_law hf
  refine ⟨μ,by simp,?_⟩
  simpa [Fin.sum_univ_succ,law,add_assoc] using eμ

def triple (x y z : Column) := law x + law y + law z

theorem endpoints :
    triple (axis east 1) (axis south 1) (axis north 1) = atom a0 + atom a1 + atom a2 ∧
    triple (opposite east 1) (opposite south 1) (opposite north 1) =
      atom b0 + atom b1 + atom b2 := by
  have h : Real.sqrt 3 / 2 ≠ -Real.sqrt 3 / 2 := by
    have : 0 < Real.sqrt 3 := by positivity
    linarith
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := unit_rows
  norm_num [triple,law,representative,axis,opposite,east,south,north,h,Ne.symm h]
  simp only [a0,a1,a2,b0,b1,b2,
    boundary ha,boundary hb,boundary hc,boundary hd,boundary he,boundary hf,and_self]

/-- Seven frames on each side. Each oriented neutral edge occurs on
both sides, as do all intermediate axial columns. -/
theorem seven {u v w : Direction} (h : Regular u v w) :
    ∃ μ ν : Measure (Bases ℂ), μ Set.univ = 7 ∧ ν Set.univ = 7 ∧
      marginal μ + triple (opposite u 1) (opposite v 1) (opposite w 1) =
      marginal ν + triple (axis u 1) (axis v 1) (axis w 1) := by
  have hs : (Real.sqrt 213)^2 = 213 := Real.sq_sqrt (by norm_num)
  have pos := ((((((supply_frame h.split.1).add
    (supply_frame h.cycle.split.1)).add
    (supply_frame h.cycle.cycle.split.1)).add
    (supply_frame h.equilateral.1)).add
    (supply_frame (h.incident hs).1)).add
    (supply_frame (h.cycle.incident hs).1)).add
    (supply_frame (h.cycle.cycle.incident hs).1)
  have neg := ((((((supply_frame h.split.2).add
    (supply_frame h.cycle.split.2)).add
    (supply_frame h.cycle.cycle.split.2)).add
    (supply_frame h.equilateral.2)).add
    (supply_frame (h.incident hs).2)).add
    (supply_frame (h.cycle.incident hs).2)).add
    (supply_frame (h.cycle.cycle.incident hs).2)
  obtain ⟨μ,hμ,eμ⟩ := pos
  obtain ⟨ν,hν,eν⟩ := neg
  refine ⟨μ,ν,by norm_num at hμ; exact hμ,by norm_num at hν; exact hν,?_⟩
  rw [eμ,eν]
  unfold triple
  ac_rfl

private theorem third_mass {μ : Measure (Bases ℂ)} (h : μ Set.univ = 7) :
    IsFiniteMeasure ((3 : ℝ≥0∞)⁻¹ • μ) ∧
      ((3 : ℝ≥0∞)⁻¹ • μ).real Set.univ = 7/3 := by
  constructor
  · constructor
    rw [Measure.smul_apply,smul_eq_mul,h]
    finiteness
  · rw [measureReal_def,Measure.smul_apply,smul_eq_mul,h,ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    norm_num

/-- The two positive components lift the double trine as measures on
rank-one matrices. Each component has mass seven thirds. -/
theorem complex_lift :
    ∃ μ ν : Measure (Bases ℂ), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      MarginalLift μ ν ∧ μ.real Set.univ = 7/3 ∧ ν.real Set.univ = 7/3 := by
  obtain ⟨μ,ν,hμ,hν,e⟩ := seven standard
  rw [endpoints.1,endpoints.2] at e
  obtain ⟨fμ,mμ⟩ := third_mass hμ
  obtain ⟨fν,mν⟩ := third_mass hν
  refine ⟨_,_,fμ,fν,?_,mμ,mν⟩
  unfold MarginalLift positiveTrine negativeTrine triangle
  rw [marginal_scale,marginal_scale,← smul_add,← smul_add,e]

/-- Upper bound for the infimum of dual total variations. -/
theorem projectiveCost_upper : projectiveCost ℂ ≤ ((14/3 : ℝ) : EReal) := by
  obtain ⟨μ,ν,hμ,hν,hl,mμ,mν⟩ := complex_lift
  have hm : mass μ ν = 14/3 := by rw [mass,mμ,mν]; norm_num
  unfold projectiveCost
  refine le_trans (b := variation μ ν) (sInf_le ⟨μ,ν,hμ,hν,hl,rfl⟩) ?_
  exact (variation_le_mass μ ν).trans_eq (congrArg (fun x : ℝ => (x : EReal)) hm)

end ProjectiveMomentLifting.ExactLift
