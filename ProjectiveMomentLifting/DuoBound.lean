import ProjectiveMomentLifting.DuoDensity

/-! Subtract twice the complementary pair average from the axial average. -/
noncomputable section
namespace ProjectiveMomentLifting.Duo
open MeasureTheory Haar JointBound
set_option maxHeartbeats 1000000

variable {f : Space → ℝ} {C : ℝ} {x w : Space}

theorem actual (hf : Measurable f) (hp : Phase f ℝ) (hb : ∀ y, |f y| ≤ C)
    (hr : ∀ v : Fin 3 → Space, Orthonormal ℝ v → |∑ i, f (v i)| ≤ 1)
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : @inner ℝ Space _ x w = 0) :
    |f x + 2 * Haar.profile ℝ x w f 0| ≤ 1 ∧
    |pair (Haar.profile ℝ x w f)| ≤ 1 ∧
    f x + 2 * Haar.profile ℝ x w f 0 - 2 * pair (Haar.profile ℝ x w f) =
      f x - ∫ y, f y * (Cyclic.density (Real.sqrt (height ℝ x y)) + 3 +
        (15/2*height ℝ x y-3/2)) ∂sphere ℝ x := by
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  have h : Positive.Frames ℝ (Fin (Module.finrank ℝ Space)) f 0 1 := by
    rw [hd]
    intro v hv
    rw [sub_zero]
    exact hr v hv
  have a := (OrbitLaw.axis_basis hx hw ho hp hf hb ⟨0,by omega⟩).bound h
  rw [hd] at a
  norm_num at a
  refine ⟨a, pair_bound (profile_measurable x w hf) (profile_bound x w hb)
    (RealAnchor.listTest hd hx hw ho hp hf hb h),?_⟩
  rw [pair_identity hx hw ho hf hp hb]
  ring

theorem bound_phase (hf : Measurable f) (hp : Phase f ℝ) (hb : ∀ y, |f y| ≤ C)
    (hr : ∀ v : Fin 3 → Space, Orthonormal ℝ v → |∑ i, f (v i)| ≤ 1)
    (hx : ‖x‖ = 1) :
    |f x - ∫ y, f y * (Cyclic.density (Real.sqrt (height ℝ x y)) + 3 +
      (15/2*height ℝ x y-3/2)) ∂sphere ℝ x| ≤ 3 := by
  obtain ⟨w,hw,ho⟩ := OrbitLaw.perpendicular (𝕜 := ℝ)
    (show 2 ≤ Module.finrank ℝ Space by simp [Space]) hx
  obtain ⟨a,d,e⟩ := actual hf hp hb hr hx hw ho
  rw [← e,abs_le]
  constructor <;> linarith [abs_le.mp a,abs_le.mp d]

theorem bound {f : Space → ℝ} (hf : Measurable f) (he : ∀ y, f (-y) = f y)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (hr : ∀ v : Fin 3 → Space, Orthonormal ℝ v → |∑ i, f (v i)| ≤ 1)
    {x : Space} (hx : ‖x‖ = 1) :
    |f x - ∫ y, f y * (Cyclic.density (Real.sqrt (height ℝ x y)) + 3 +
      (15/2*height ℝ x y-3/2)) ∂sphere ℝ x| ≤ 3 := by
  apply bound_phase hf _ hb hr hx
  intro z hz y
  rw [Real.norm_eq_abs] at hz
  rcases eq_or_eq_neg_of_abs_eq hz with h|h
  · rw [h,one_smul]
  · rw [h,neg_one_smul,he]
