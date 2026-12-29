import ProjectiveMomentLifting.TripleTilt
import ProjectiveMomentLifting.RealAnchorProjection

namespace ProjectiveMomentLifting.Triple
open MeasureTheory Haar OrbitLaw Positive Transfer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1400000
theorem realProjection (hd : Module.finrank ℝ E = 3)
    {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (hl : (sphere ℝ a).map (height ℝ a) = Beta.base 3 (1/2))
    {f : E → ℝ} (hp : Phase f ℝ) (hf : Measurable f) {C B : ℝ}
    (hb : ∀ y, |f y| ≤ C) (hr : Frames ℝ (Fin (Module.finrank ℝ E)) f 0 B) :
    -5*B/3-(11/7+1/3)*(B-3*(∫ y, f y ∂sphere ℝ a)) ≤
      f x - 15/2*(∫ y, height ℝ x y * f y ∂sphere ℝ a) + 5/2*(∫ y, f y ∂sphere ℝ a) := by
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
  let h := profile ℝ x w f
  have mh : Measurable h := profile_measurable x w hf
  have bh : ∀ t, |h t| ≤ C := profile_bound x w hb
  have test (p : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
      |∑ i, h (p i)| ≤ B := by
    rw [Fin.sum_univ_three] at hs ⊢
    have e := RealAnchor.listTest hd hx hw ho hp hf hb hr [p 0,p 1,p 2]
      (by simp) (by simp [hn]) (by simpa [add_assoc] using hs)
    simpa [h,add_assoc] using e
  have low := tailLower mh bh (fun p hn hs => (abs_le.mp (test p hn hs)).2)
  have pair : |∫ q, ∑ i, h (q i) ∂LowLists.pair.μ| ≤ B := by
    rw [← Real.norm_eq_abs]
    have e := norm_integral_le_of_norm_le_const (μ := LowLists.pair.μ)
      (f := fun q => ∑ i, h (q i)) (C := B) (by
        filter_upwards [LowLists.pair.support] with q hq
        exact test q hq.1 hq.2)
    simpa [Measure.real] using e
  have eq := LowLists.difference mh bh
  unfold h at low eq pair
  rw [ht,hm] at eq
  rw [hm] at low
  linarith only [low,eq,(abs_le.mp pair).2,(abs_le.mp h₁).1]

end ProjectiveMomentLifting.Triple
