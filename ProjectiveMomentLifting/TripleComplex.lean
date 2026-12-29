import ProjectiveMomentLifting.RealAnchorProjection

namespace ProjectiveMomentLifting.Triple
open MeasureTheory Haar OrbitLaw Positive Transfer Grouped
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1400000
theorem complexProjection (hd : Module.finrank ℂ E = 3)
    {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (hl : (sphere ℂ a).map (height ℂ a) = Beta.base 3 1)
    {f : E → ℝ} (hp : Phase f ℂ) (hf : Measurable f) {C B : ℝ}
    (hb : ∀ y, |f y| ≤ C) (hr : Frames ℂ (Fin (Module.finrank ℂ E)) f 0 B) :
    |f x - 12*(∫ y, height ℂ x y * f y ∂sphere ℂ a)| ≤ 3*B := by
  let p : Plan := ⟨3,1,Or.inr ⟨rfl,le_rfl⟩⟩
  have hd' : p.d = Module.finrank ℂ E := hd.symm
  obtain ⟨w,hw,ho⟩ := perpendicular (by omega : 2 ≤ Module.finrank ℂ E) hx
  have he := (one_axis ha hx).trans hl
  have hm := disintegrate hx hw ho ha hp hf hb (b := fun _ => (1:ℝ)) measurable_const
    (B := 1) (fun _ _ => by norm_num)
  have ht := disintegrate hx hw ho ha hp hf hb (b := fun t => t) measurable_id
    (B := 1) (fun t h => by rw [abs_of_nonneg h.1]; exact h.2)
  rw [he] at ht hm
  simp only [one_mul] at hm
  have h₁ := (axis_basis hx hw ho hp hf hb ⟨0,by omega⟩).bound hr
  have h₂ := (grouped_remainder hx hw ho hp hf hb p hd').bound hr
  simp only [sub_zero,← hd'] at h₁ h₂
  rw [Kernels.tilted p (profile_measurable x w hf) C (fun t _ => profile_bound x w hb t)] at h₂
  norm_num [p,Plan.z,Plan.j,Plan.r,Plan.a] at h₁ h₂
  rw [ht] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end ProjectiveMomentLifting.Triple
