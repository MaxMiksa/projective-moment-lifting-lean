import ProjectiveMomentLifting.HigherLiftMoments
import ProjectiveMomentLifting.Growth

/-! The high-order two-law comparison for a concrete isotropic average. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Haar OrbitLaw
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => @inner 𝕜 E _
local notation "G" => unitary (E →L[𝕜] E)
variable {a w : E} {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {B C : ℝ}

open PlaneMoments
variable (p : Plan) (b : OrthonormalBasis (Fin p.d) 𝕜 E)

/-- The centered defect in the averages over a random two-plane. -/
def defect (p : Plan) (F : ℝ → ℝ) (m : ℝ) (i : ℕ) :=
  let g := shift p (1/(p.n:ℝ)) F m
  g i 0 + g 0 i - 2 * mix i g

include b in
theorem estimate (hn : GammaRatio.shape 𝕜 = 1/(p.n:ℝ))
    (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hi : ∀ y : E, ‖y‖ = 1 → (p.d:ℝ)*(∫ x, height 𝕜 x y ∂μ) = 1)
    (hf : Measurable f) (hp : Phase f 𝕜) (hc : ∀ y, |f y| ≤ C)
    (hB : 0 ≤ B) (hr : ∀ u : OrthonormalBasis (Fin p.d) 𝕜 E, |∑ i, f (u i)| ≤ B)
    (h : ∀ i, 2 ≤ i → i ≤ p.j →
      |defect p (test 𝕜 a w μ f) (∫ y, f y ∂sphere 𝕜 a) i| ≤
        25*(i:ℝ)*8^i*(B/(p.d:ℝ)^(5/4:ℝ))) :
    |(p.d:ℝ)*(∫ x, f x ∂μ)| ≤ upper p * B := by
  have hα : 0 < 1/(p.n:ℝ) := by linarith [shape_lower p]
  have he : (p.n:ℝ)*(1/(p.n:ℝ)) = 1 := by
    rcases p.field with h|h <;> rw [h] <;> norm_num
  have hm := measurable_test (𝕜 := 𝕜) a w μ hf
  have hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, |test 𝕜 a w μ f t| ≤ C := fun t _ => test_bound a w hc t
  have hq := simplex_test b ha hw ho hs hf hp hc hr
  have hA := hq (ListLaws.first ⟨0,by have := dim p;omega⟩)
  rw [ListLaws.first_mean,at_one ha w hs hf] at hA
  obtain ⟨q,eq⟩ := Growth.random_lists p hα he
  have hQ := hq q
  rw [eq hm hb] at hQ
  obtain ⟨h₀,h₁⟩ := initial p b hn ha hw ho hs hi hf hp hc
  obtain ⟨hu,hv⟩ := PlaneMoments.estimate p (shape_lower p) hm hb
    (u := B/(p.d:ℝ)^(5/4:ℝ)) (by positivity) h₀ h₁ h
  simp only [shift,Nat.cast_zero,add_zero] at hu hv
  exact HigherBeta.anchor p hA hQ (haar_mean b ha hf hc hr) hu hv

/-- A scalar correlation estimate for every isotropic measure. -/
def Correlation (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : Plan) : Prop :=
  ∀ (a w : E), ‖a‖ = 1 → ‖w‖ = 1 → @inner 𝕜 E _ a w = 0 →
  ∀ μ : Measure E, IsProbabilityMeasure μ → (∀ᵐ x ∂μ, ‖x‖ = 1) →
    (∀ y : E, ‖y‖ = 1 → (p.d:ℝ)*(∫ x, height 𝕜 x y ∂μ) = 1) →
  ∀ f : E → ℝ, Measurable f → Phase f 𝕜 → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
  ∀ B : ℝ, 0 ≤ B → (∀ u : OrthonormalBasis (Fin p.d) 𝕜 E, |∑ i, f (u i)| ≤ B) →
  ∀ i, 2 ≤ i → i ≤ p.j →
    |defect p (test 𝕜 a w μ f) (∫ y, f y ∂sphere 𝕜 a) i| ≤
      25*(i:ℝ)*8^i*(B/(p.d:ℝ)^(5/4:ℝ))

end ProjectiveMomentLifting.HigherLift
