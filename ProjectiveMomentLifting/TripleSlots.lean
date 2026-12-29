import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ProjectiveMomentLifting.Triple

private theorem product_bound {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : A+B+C ≤ 3/4) : 4*A*B*C ≤ (1-A-B-C)^2 := by
  have h₁ : 4*A*B ≤ (3/4-C)^2 := by
    nlinarith [sq_nonneg (A-B)]
  have h₂ := mul_nonneg (show 0 ≤ 1-C by linarith) (sq_nonneg (C-1/4))
  nlinarith [mul_le_mul_of_nonneg_right h₁ hc]

/- Use the root to the right of the vertex so the denominators stay
positive even when the second or third overlap vanishes. The first zero
overlap has a direct boundary solution. -/
set_option maxHeartbeats 800000 in
theorem slots {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : A+B+C ≤ 3/4) :
    ∃ a b c : ℝ, a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1 ∧
      c ∈ Set.Icc (0:ℝ) 1 ∧ (1-a)*(1-b) = A ∧ b*c = B ∧ (1-c)*a = C := by
  rcases ha.eq_or_lt with ha'|ha'
  · have hp : 0 < 1-C := by linarith
    refine ⟨1,B/(1-C),1-C,⟨zero_le_one,le_rfl⟩,
      ⟨div_nonneg hb hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩,
      ⟨hp.le,by linarith⟩,by simp [← ha'],div_mul_cancel₀ _ hp.ne',by ring⟩
  let v := (1-A+C-B)/(2*(1-B))
  let f := fun a : ℝ => (1-A-a)*(a-C)-B*a*(1-a)
  have hp : 0 < 2*(1-B) := by linarith
  have hv : 2*(1-B)*v = 1-A+C-B := mul_div_cancel₀ _ hp.ne'
  have hl : C < v := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith
  have hu : v ≤ 1-A := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith
  have hv' : 0 ≤ f v := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(1-B) by linarith)
    have e : 4*(1-B)*f v = (1-A-B-C)^2-4*A*B*C -
        (2*(1-B)*v-(1-A+C-B))^2 := by unfold f; ring
    rw [e,hv,sub_self]
    linarith [product_bound ha hb hc h]
  have he : f (1-A) ≤ 0 := by
    unfold f
    rw [sub_self,zero_mul,zero_sub,neg_nonpos]
    exact mul_nonneg (mul_nonneg hb (by linarith)) (by linarith)
  obtain ⟨a,⟨al,au⟩,ea⟩ := intermediate_value_Icc' hu
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨he,hv'⟩)
  have ap : 0 < a := by linarith
  have aq : 0 < 1-a := by linarith
  refine ⟨a,(1-A-a)/(1-a),(a-C)/a,⟨ap.le,by linarith⟩,
    ⟨div_nonneg (by linarith) aq.le,(div_le_iff₀ aq).mpr (by linarith)⟩,
    ⟨div_nonneg (by linarith) ap.le,(div_le_iff₀ ap).mpr (by linarith)⟩,?_,?_,?_⟩
  · field_simp
  · unfold f at ea
    field_simp
    linarith
  · field_simp

end ProjectiveMomentLifting.Triple
