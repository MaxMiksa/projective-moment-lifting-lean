import ProjectiveMomentLifting.Prices
import ProjectiveMomentLifting.TrineBounds

/-! Three equivalent budgets: continuous tests, Borel tests, and total
variation of a countably additive signed lift. The two finite measures
represent a difference; no disjoint-support condition is imposed. -/
noncomputable section
namespace ProjectiveMomentLifting.Prices
open MeasureTheory TrineBounds BoundedContinuousFunction

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
  (e : ι → Y → X) (σ τ : Measure X) [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def transport : EReal :=
  sInf {t | ∃ μ ν : Measure Y, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    marginal e μ + τ = marginal e ν + σ ∧ variation μ ν = t}

def borelValue : EReal :=
  sSup {t | ∃ f : X → ℝ, Measurable f ∧ (∃ M, ∀ x, |f x| ≤ M) ∧
    (∀ y, |values e f y| ≤ 1) ∧ t = (((∫ x, f x ∂σ) - ∫ x, f x ∂τ : ℝ) : EReal)}

theorem borel_le (he : ∀ i, Measurable (e i)) : borelValue e σ τ ≤ transport e σ τ := by
  apply sSup_le
  rintro _ ⟨f,hf,⟨M,hm⟩,hu,rfl⟩
  apply le_sInf
  rintro _ ⟨μ,ν,hμ,hν,h,rfl⟩
  have t := congrArg (fun a : Measure X => ∫ x, f x ∂a) h
  dsimp only at t
  rw [integral_add_measure (integrable hf hm _) (integrable hf hm _),
    integral_add_measure (integrable hf hm _) (integrable hf hm _),
    integrate e he hf hm,integrate e he hf hm] at t
  exact le_sSup ⟨_,⟨values e f,Finset.measurable_sum _ (fun i _ => hf.comp (he i)),hu,
    by linarith⟩,rfl⟩

variable [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  [TopologicalSpace Y] [T2Space Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
local notation "D" => (X →ᵇ ℝ)

def continuousValue : EReal :=
  sSup {t | ∃ f : D, (∀ y, |values e f y| ≤ 1) ∧ t = ((functional σ τ f : ℝ) : EReal)}

omit [HasOuterApproxClosed X] [MeasurableSpace Y] [TopologicalSpace Y] [T2Space Y]
  [BorelSpace Y] [CompactSpace Y] [Nonempty Y] in
theorem continuous_le : continuousValue e σ τ ≤ borelValue e σ τ := by
  apply sSup_le
  rintro _ ⟨f,h,rfl⟩
  exact le_sSup ⟨f,f.continuous.measurable,⟨‖f‖,fun x =>
    (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)⟩,h,rfl⟩

theorem min_le (he : ∀ i, Continuous (e i)) :
    (cost e σ τ : EReal) ≤ continuousValue e σ τ := by
  have hz : ((0:ℝ) : EReal) ≤ continuousValue e σ τ :=
    le_sSup ⟨0,by simp [values],by simp⟩
  by_contra! h
  obtain ⟨B,hl,hu⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have hb := EReal.coe_lt_coe_iff.mp (hz.trans_lt hl)
  apply not_le_of_gt (EReal.coe_lt_coe_iff.mp hu)
  apply cost_le
  apply existence e σ τ he hb.le
  intro f
  let R := ‖columnSum e he f‖
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := R + ε/B
  have ht : 0 < t := add_pos_of_nonneg_of_pos (norm_nonneg _) (div_pos hε hb)
  have hu' : R ≤ t := le_add_of_nonneg_right (div_pos hε hb).le
  have hs (c : ℝ) (hc : |c| = 1) : c * functional σ τ f ≤ B * R + ε := by
    have l : ((functional σ τ ((c/t) • f) : ℝ) : EReal) ≤ continuousValue e σ τ := by
      apply le_sSup
      refine ⟨(c/t) • f,fun y => ?_,rfl⟩
      change |∑ i, (c/t)*f (e i y)| ≤ 1
      rw [← Finset.mul_sum,abs_mul,abs_div,hc,abs_of_pos ht,one_div,
        inv_mul_le_iff₀ ht,mul_one]
      exact ((Real.norm_eq_abs _).symm.trans_le
        ((columnSum e he f).norm_coe_le_norm y)).trans hu'
    have q := EReal.coe_le_coe_iff.mp (l.trans hl.le)
    rw [map_smul,smul_eq_mul,div_mul_eq_mul_div,div_le_iff₀ ht] at q
    rw [show B*R+ε = B*t by unfold t;rw [mul_add,mul_div_cancel₀ _ hb.ne']]
    exact q
  change |functional σ τ f| ≤ B*R+ε
  rw [abs_le]
  constructor <;> linarith [hs 1 (by norm_num),hs (-1) (by norm_num)]

theorem identification (he : ∀ i, Continuous (e i)) {B : ℝ} (h : Lifts e σ τ B) :
    continuousValue e σ τ = borelValue e σ τ ∧ borelValue e σ τ = transport e σ τ ∧
    transport e σ τ = (cost e σ τ : EReal) := by
  have h₁ := continuous_le e σ τ
  have h₂ := borel_le e σ τ (fun i => (he i).measurable)
  have h₃ : transport e σ τ ≤ (cost e σ τ : EReal) := by
    obtain ⟨μ,ν,hμ,hν,hm,hl⟩ := attained e σ τ he h
    exact le_trans (show transport e σ τ ≤ variation μ ν from sInf_le ⟨μ,ν,hμ,hν,hl,rfl⟩)
      ((variation_le_mass μ ν).trans (EReal.coe_le_coe_iff.mpr hm))
  have h₄ := min_le e σ τ he
  exact ⟨le_antisymm h₁ (h₂.trans (h₃.trans h₄)),le_antisymm h₂ (h₃.trans (h₄.trans h₁)),
    le_antisymm h₃ (h₄.trans (h₁.trans h₂))⟩

end ProjectiveMomentLifting.Prices
