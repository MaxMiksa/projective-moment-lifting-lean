import ProjectiveMomentLifting.GammaBounds
import ProjectiveMomentLifting.HighOrder
import ProjectiveMomentLifting.ListLaws

/-! The concrete fixed-target supremum is finite in the grouped range.
Only the high-order finite estimate is needed for the asymptotic passage. -/
noncomputable section
namespace ProjectiveMomentLifting.Growth
open MeasureTheory Filter Asymptotics HighOrder GammaBounds Simplex
open scoped Topology

variable (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}

def coefficient (d : ℕ) := (Extrema.gamma 𝕜 d).toReal

theorem finite (p : Grouped.Plan) (hn : GammaRatio.shape 𝕜 = p.a) :
    Extrema.gamma 𝕜 p.d ≠ ⊤ ∧ Extrema.gamma 𝕜 p.d ≠ ⊥ := by
  have h := Extrema.gamma_lower 𝕜 (show 3 ≤ p.d by have := p.valid;omega)
  exact ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (grouped_gamma p hn),
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h⟩

theorem lower (hn : n = 1 ∨ n = 2) (hf : GammaRatio.shape 𝕜 = 1/(n:ℝ)) :
    ∀ᶠ d : ℕ in atTop, 2*(d:ℝ)-1 ≤ coefficient 𝕜 d := by
  filter_upwards [eventually_ge_atTop 4] with d hd
  let p : Grouped.Plan := ⟨d,n,by omega⟩
  exact EReal.toReal_le_toReal (Extrema.gamma_lower 𝕜 (by omega : 3 ≤ d))
    (EReal.coe_ne_bot _) (finite 𝕜 p hf).1

def Estimate (n : ℕ) :=
  ∀ p : HighOrder.Plan, p.n = n → Bound 𝕜 (plane 𝕜 p.d) p.d (upper p)

theorem upper_bound (h : Estimate 𝕜 n) (p : HighOrder.Plan) (he : p.n = n) :
    coefficient 𝕜 p.d ≤ upper p := by
  have hd : 3 ≤ p.d := by nlinarith [p.order,p.threshold]
  exact EReal.toReal_le_toReal (fix_target hd (h p he))
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (Extrema.gamma_lower 𝕜 hd))
    (EReal.coe_ne_top _)

theorem asymptotic (hn : n = 1 ∨ n = 2) (hf : GammaRatio.shape 𝕜 = 1/(n:ℝ))
    (h : Estimate 𝕜 n) :
    (fun d => coefficient 𝕜 d - 2*d) =O[atTop] (fun d : ℕ => (d:ℝ) / Real.log d) ∧
    Tendsto (fun d => coefficient 𝕜 d / (d:ℝ)) atTop (𝓝 2) :=
  ⟨parseval_rate _ _ hn (lower 𝕜 hn hf) (upper_bound 𝕜 h),
   parseval_limit _ _ hn (lower 𝕜 hn hf) (upper_bound 𝕜 h)⟩

theorem random_lists (p : HighOrder.Plan) {a : ℝ} (ha : 0 < a) (he : (p.n:ℝ)*a = 1) :
    ∃ q : ListLaws.Law p.d, ∀ {f : ℝ → ℝ}, Measurable f → ∀ {C : ℝ},
      (∀ t ∈ Set.Ioo (0:ℝ) 1, |f t| ≤ C) →
      (∫ t, ∑ i, f (t i) ∂q.μ) =
        p.z * f 0 + (p.k * (∫ t, f t ∂Beta.law (a+p.j) ((p.d-1 : ℝ)*a)) +
        p.r * (∫ t, f t ∂Beta.law a ((p.d-1 : ℝ)*a+p.j))) := by
  have hs := p.counts
  have hd : p.z+p.k+p.r = p.d := by omega
  have ht : p.k*(p.n*p.j+1)+p.r = p.d+p.n*p.j := by
    rw [mul_comm,add_comm (p.n*p.j),add_comm]
    exact Nat.mod_add_div _ _
  have hl : 2 ≤ p.k+p.r := by
    by_contra! hh
    have hb : p.n*p.j ≤ 2*p.j := by rcases p.field with h|h <;> rw [h] <;> omega
    have h₁ := Nat.mul_le_mul_right (p.n*p.j+1) (show p.k ≤ 1 by omega)
    nlinarith [p.order,p.threshold]
  refine ⟨ListLaws.blocks hd hl (p.n*p.j) ha,?_⟩
  intro f hf C hb
  rw [ListLaws.block_mean _ _ _ ht hf hb,Nat.cast_mul,mul_right_comm (p.n:ℝ),he,one_mul]

end ProjectiveMomentLifting.Growth
