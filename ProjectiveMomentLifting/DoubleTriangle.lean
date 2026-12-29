import ProjectiveMomentLifting.SeedDegree
import ProjectiveMomentLifting.CubicRoot
import ProjectiveMomentLifting.SeedGraph
import ProjectiveMomentLifting.Specialization
import ProjectiveMomentLifting.TrineLift
import ProjectiveMomentLifting.ExactLift

/-! The two residue maps exclude different collisions. No compatibility
between the maps is used. -/
noncomputable section
namespace ProjectiveMomentLifting.DoubleTriangle
open Curves Orbit Residues TrineBounds
open TrineLift

theorem independence : SeedGraph.Independent (2*rho) where
  base := SeedField.base SeedField.integral SeedField.degree
  first := SeedField.first SeedField.integral SeedField.degree
  second := SeedField.second SeedField.integral SeedField.degree

theorem reduction {c : Params} (a : Arithmetic c) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F c.p), Nonempty (Place c F) := by
  letI : Fact c.p.Prime := ⟨a.prime⟩
  obtain ⟨S,φ,⟨hr,er⟩,⟨hs,es⟩,⟨ht,et⟩⟩ := SeedGraph.specialization a independence
  exact exists_place_of_roots a S φ hr hs ht er es et

theorem no_conflicts : Exclusions := by
  obtain ⟨F,fi,fc,⟨a⟩⟩ := reduction arithmetic49
  obtain ⟨K,ki,kc,⟨b⟩⟩ := reduction arithmetic76
  exact exclusions a b

theorem real_quotient : 7/3 ≤ Finite.Cquot ℝ 3 :=
  quotient_real no_conflicts

theorem complex_quotient : 7/3 ≤ Finite.Cquot ℂ 3 :=
  quotient_complex no_conflicts

theorem real_lower : ((14/3 : ℝ) : EReal) ≤ projectiveCost ℝ :=
  transport no_conflicts ℝ

theorem complex_exact : projectiveCost ℂ = ((14/3 : ℝ) : EReal) :=
  le_antisymm ExactLift.projectiveCost_upper (transport no_conflicts ℂ)

end ProjectiveMomentLifting.DoubleTriangle
