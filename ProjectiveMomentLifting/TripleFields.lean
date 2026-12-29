import ProjectiveMomentLifting.TripleAverage
import ProjectiveMomentLifting.TripleReal

namespace ProjectiveMomentLifting.Triple
open MeasureTheory Haar Positive
open scoped InnerProductSpace

def Upper (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ℝ) : Prop :=
  ∀ (f : E → ℝ) (C B : ℝ), @Measurable E ℝ (borel E) _ f → Phase f 𝕜 →
    (∀ y, |f y| ≤ C) → Frames 𝕜 (Fin (Module.finrank 𝕜 E)) f 0 B →
    ∀ {ι : Type} [Fintype ι] (x : ι → E) (w : ι → ℝ),
    (∀ i, ‖x i‖ = 1) → (∀ i, 0 < w i) → (∑ i, w i = 1) →
    (∀ y, ‖y‖ = 1 → ∑ i, w i * ‖⟪x i,y⟫_𝕜‖^2 = 1/3) →
    3*(∑ i, w i * f (x i)) ≤ (13-4/K)*B

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem summed {f : E → ℝ} {B : ℝ} (hd : Module.finrank 𝕜 E = 3)
    (hr : Frames 𝕜 (Fin (Module.finrank 𝕜 E)) f 0 B)
    (u : OrthonormalBasis (Fin 3) 𝕜 E) : |∑ i, f (u i)| ≤ B := by
  rw [hd] at hr
  simpa only [sub_zero] using hr u u.orthonormal

set_option maxHeartbeats 1500000

section Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V]

theorem realUpper (b : OrthonormalBasis (Fin 3) ℝ V) : Upper ℝ V (47/7) := by
  intro f C B hf hp hb hr ι _ x w hx hw hm iso
  letI := borel V
  letI : BorelSpace V := ⟨rfl⟩
  have hd : Module.finrank ℝ V = 3 := by simpa using Module.finrank_eq_card_basis b.toBasis
  obtain ⟨a,ha,hl⟩ := Dirichlet.axis (by omega : 2 ≤ Module.finrank ℝ V) Dirichlet.real_shape
  rw [hd] at hl
  push_cast at hl
  have mean := (OrbitLaw.haar_basis ha hf hb).bound hr
  rw [sub_zero,hd] at mean
  push_cast at mean
  refine estimate b (support (𝕜 := ℝ) ha) x w hx hw hm iso hf hb (summed hd hr)
    (l := 5/2) (D := B-3*(∫ y, f y ∂sphere ℝ a)) (c := 11/7)
    (by norm_num) (by norm_num) (sub_nonneg.mpr (abs_le.mp mean).2) ?_ ?_
  · intro z hz
    unfold residual
    linarith only [realProjection hd ha hz hl hp hf hb hr]
  · intro z hz
    unfold residual
    linarith only [(abs_le.mp (RealAnchor.projection hd ha hz hl hp hf hb hr)).2]
end Real

section Complex
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

theorem complexUpper (b : OrthonormalBasis (Fin 3) ℂ V) : Upper ℂ V 6 := by
  intro f C B hf hp hb hr ι _ x w hx hw hm iso
  letI := borel V
  letI : BorelSpace V := ⟨rfl⟩
  have hd : Module.finrank ℂ V = 3 := by simpa using Module.finrank_eq_card_basis b.toBasis
  obtain ⟨a,ha,hl⟩ := Dirichlet.axis (by omega : 2 ≤ Module.finrank ℂ V) Dirichlet.complex_shape
  rw [hd] at hl
  norm_num at hl
  have mean := (OrbitLaw.haar_basis ha hf hb).bound hr
  rw [sub_zero,hd] at mean
  push_cast at mean
  refine estimate b (support (𝕜 := ℂ) ha) x w hx hw hm iso hf hb (summed hd hr)
    (l := 4) (D := B-3*(∫ y, f y ∂sphere ℂ a)) (c := 1)
    le_rfl (by norm_num) (sub_nonneg.mpr (abs_le.mp mean).2) ?_ ?_
  · intro z hz
    unfold residual
    linarith only [(abs_le.mp (complexProjection hd ha hz hl hp hf hb hr)).1]
  · intro z hz
    unfold residual
    linarith only [(abs_le.mp (complexProjection hd ha hz hl hp hf hb hr)).2,
      (abs_le.mp mean).2]
end Complex

end ProjectiveMomentLifting.Triple
