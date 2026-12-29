import ProjectiveMomentLifting.Prices
import ProjectiveMomentLifting.JointBound

/-! The continuous separation bound for one signed projector target
gives a pair of finite Borel measures on the actual orthogonal bases. -/
noncomputable section
namespace ProjectiveMomentLifting.TrineDual
open MeasureTheory TrineBounds Triangles Quotient
open scoped BoundedContinuousFunction ENNReal
local notation "Y" => Bases ℝ
local notation "X" => MatrixSpace
local notation "D" => (X →ᵇ ℝ)

instance : T2Space Y := inferInstanceAs (T2Space {U : Square ℝ 3 // Basis U})

instance : Nonempty Y := by
  let u : Square ℝ 3 := fun i j => if i = j then 1 else 0
  refine ⟨⟨u,?_,?_⟩⟩ <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> norm_num [u,Fin.sum_univ_succ]

instance : CompactSpace Y := by
  have hc : IsClosed {U : Square ℝ 3 | Basis U} := by
    simp only [Quotient.Basis,Quotient.Gram,Set.setOf_and,Set.setOf_forall]
    apply IsClosed.inter <;>
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (continuous_finset_sum _ fun k _ => by simp; fun_prop) continuous_const
  have ht : IsCompact (Metric.closedBall (0 : Square ℝ 3) 1) := isCompact_closedBall _ _
  change CompactSpace {U : Square ℝ 3 // Quotient.Basis U}
  apply isCompact_iff_compactSpace.mp
  apply ht.of_isClosed_subset hc
  intro U hu
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have ht : ‖U i j‖^2 ≤ ∑ k, ‖U i k‖^2 :=
    Finset.single_le_sum (f := fun k => ‖U i k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he : (∑ k, ‖U i k‖^2) = 1 := row_unit hu i
  nlinarith

theorem coord (i : Fin 3) : Continuous (coordinate (K := ℝ) i) :=
  continuous_projector.comp ((continuous_apply i).comp
    (continuous_subtype_val (p := Basis (K := ℝ) (d := 3))))

theorem triangle_eval (f : D) (u v w : Row) :
    (∫ M, f M ∂triangle u v w) =
      (f (projector (realPlane (K := ℝ) u)) + f (projector (realPlane (K := ℝ) v)) +
       f (projector (realPlane (K := ℝ) w)))/3 := by
  have hi (x : Row) : Integrable (⇑f) (atom x) := integrable_dirac
  rw [triangle,integral_smul_measure,integral_add_measure ((hi u).add_measure (hi v)) (hi w),
    integral_add_measure (hi u) (hi v)]
  simp [atom]
  ring

local instance : IsProbabilityMeasure positiveTrine := triangle_prob _ _ _
local instance : IsProbabilityMeasure negativeTrine := triangle_prob _ _ _

def probe (f : D) (x : Vec ℝ 3) := f (projector x)

theorem pair (f : D) : Prices.functional positiveTrine negativeTrine f = tau (probe f) := by
  change (∫ M, f M ∂triangle a0 a1 a2) - (∫ M, f M ∂triangle b0 b1 b2) = _
  rw [triangle_eval,triangle_eval]
  rfl

theorem even (f : D) (x : Vec ℝ 3) : probe f (-x) = probe f x := by
  have h : -x = fun i => (-1:ℝ) * x i := by ext; simp
  rw [probe,probe,h,projector_phase _ _ (by norm_num)]

theorem transport {B : ℝ} (hB : 0 < B)
    (ht : ∀ g : Vec ℝ 3 → ℝ, Continuous g → (∀ x, g (-x) = g x) →
      (∀ U : Square ℝ 3, Basis U → |∑ i, g (U i)| ≤ 1) → tau g ≤ B) :
    projectiveCost ℝ ≤ (B : EReal) := by
  have h : ∀ f : D, |Prices.functional positiveTrine negativeTrine f| ≤
      B*‖Prices.columnSum coordinate coord f‖ := by
    intro f
    let R := ‖Prices.columnSum coordinate coord f‖
    rw [pair]
    apply le_of_forall_pos_le_add
    intro ε hε
    let t := R + ε/B
    have hp : 0 < t := add_pos_of_nonneg_of_pos (norm_nonneg _) (div_pos hε hB)
    have hl : R ≤ t := le_add_of_nonneg_right (div_pos hε hB).le
    have h₁ (a : ℝ) (ha : |a| = 1) : a * tau (probe f) ≤ B * t := by
      let g := fun x => a * probe f x / t
      have hg : Continuous g := (continuous_const.mul
        (f.continuous.comp continuous_projector)).div_const _
      have he : ∀ x, g (-x) = g x := by intro x;unfold g;rw [even]
      have hu (U : Square ℝ 3) (hU : Basis U) : |∑ i, g (U i)| ≤ 1 := by
        unfold g
        rw [← Finset.sum_div,← Finset.mul_sum,abs_div,abs_mul,ha,one_mul,abs_of_pos hp,
          div_le_iff₀ hp,one_mul]
        rw [← Real.norm_eq_abs]
        exact ((Prices.columnSum coordinate coord f).norm_coe_le_norm (⟨U,hU⟩ : Y)).trans hl
      have hq : tau g = a * tau (probe f) / t := by
        simp only [tau,gap,plus,minus,g,Function.comp_apply]
        ring
      exact (div_le_iff₀ hp).mp (hq ▸ ht g hg he hu)
    have hh : B*t = B*R+ε := by unfold t;rw [mul_add,mul_div_cancel₀ _ hB.ne']
    change |tau (probe f)| ≤ B*R+ε
    rw [← hh,abs_le]
    constructor <;> linarith [h₁ 1 (by norm_num),h₁ (-1) (by norm_num)]
  obtain ⟨μ,ν,hμ,hν,hm,he⟩ := Prices.existence _ _ _ coord hB.le h
  refine le_trans (sInf_le (s := {c | ∃ μ ν : Measure Y, IsFiniteMeasure μ ∧
    IsFiniteMeasure ν ∧ MarginalLift μ ν ∧ variation μ ν = c})
    ⟨μ,ν,hμ,hν,he,rfl⟩) ?_
  exact (variation_le_mass μ ν).trans (EReal.coe_le_coe_iff.mpr hm)

end ProjectiveMomentLifting.TrineDual
