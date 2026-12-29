import ProjectiveMomentLifting.GammaBounds

/-! Projection onto quadratic functions on the real two-sphere. -/
noncomputable section
namespace ProjectiveMomentLifting.RealAnchor
open MeasureTheory Haar OrbitLaw Positive Transfer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
local notation "N" => Fin (Module.finrank ℝ E)

set_option maxHeartbeats 1200000

section
variable [MeasurableSpace E] [BorelSpace E]

/-- Extend a probability list by zeros and realize the resulting heights in a basis. -/
theorem listTest (hd : Module.finrank ℝ E = 3)
    {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : @inner ℝ E _ x w = 0)
    {f : E → ℝ} (hp : Phase f ℝ) (hf : Measurable f) {C B : ℝ}
    (hb : ∀ y, |f y| ≤ C) (hr : Frames ℝ N f 0 B) :
    Reflection.test (profile ℝ x w f) 0 B := by
  intro l hl hn hs
  let e : (Fin l.length ⊕ Fin (3-l.length)) ≃ N :=
    finSumFinEquiv.trans (finCongr (by omega))
  let p := fun i => Sum.elim l.get (fun _ => (0:ℝ)) (e.symm i)
  have hn' (i) : 0 ≤ p i := by
    unfold p
    cases e.symm i with
    | inl k => exact hn _ (l.get_mem k)
    | inr k => exact le_rfl
  have hs' : ∑ i, p i = 1 := by
    rw [← Equiv.sum_comp e p,Fintype.sum_sum_type]
    simp [p,← List.sum_ofFn,hs]
  have h := (basis_marginals (ν := Measure.dirac (0:ℝ)) hx hw ho hp hf hb
    (fun _ => p) (fun _ => measurable_const) (fun _ => hn') (fun _ => hs')).bound hr
  have he : (l.map (profile ℝ x w f)).sum = ∑ i, profile ℝ x w f (l.get i) := by
    simpa only [List.ofFn_get, List.map_ofFn,List.sum_ofFn,Function.comp_apply] using
      congrArg List.sum (List.map_ofFn l.get (profile ℝ x w f))
  rw [he]
  simp [Measure.real] at h
  rw [← Equiv.sum_comp e (fun i => profile ℝ x w f (p i)), Fintype.sum_sum_type] at h
  simpa [p,Nat.cast_sub hl] using h

theorem projection (hd : Module.finrank ℝ E = 3)
    {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (hl : (sphere ℝ a).map (height ℝ a) = Beta.base 3 (1/2))
    {f : E → ℝ} (hp : Phase f ℝ) (hf : Measurable f) {C B : ℝ}
    (hb : ∀ y, |f y| ≤ C) (hr : Frames ℝ N f 0 B) :
    |f x - 3*((3*(1/2)+1)*(∫ y, height ℝ x y * f y ∂sphere ℝ a) -
      (1/2)*(∫ y, f y ∂sphere ℝ a))| ≤ 4*B := by
  obtain ⟨w,hw,ho⟩ := perpendicular (by omega : 2 ≤ Module.finrank ℝ E) hx
  have he := (one_axis ha hx).trans hl
  have hm := disintegrate hx hw ho ha hp hf hb (b := fun _ => (1:ℝ)) measurable_const
    (B := 1) (fun _ _ => by norm_num)
  have ht := disintegrate hx hw ho ha hp hf hb (b := fun t => t) measurable_id
    (B := 1) (fun t h => by rw [abs_of_nonneg h.1]; exact h.2)
  rw [he] at ht hm
  simp only [one_mul] at hm
  have h₁ := (axis_basis hx hw ho hp hf hb ⟨0,by omega⟩).bound hr
  rw [hd] at h₁
  push_cast at h₁
  have h₂ := Reflection.combine (profile_measurable (𝕜 := ℝ) x w hf) (profile_bound (𝕜 := ℝ) x w hb)
    (listTest hd hx hw ho hp hf hb hr)
  have h₃ := Exceptional.difference (profile_measurable (𝕜 := ℝ) x w hf) (fun t _ => profile_bound (𝕜 := ℝ) x w hb t)
  rw [ht,hm] at h₃
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end

end ProjectiveMomentLifting.RealAnchor
