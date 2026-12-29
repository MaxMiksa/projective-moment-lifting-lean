import ProjectiveMomentLifting.Haar
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace ProjectiveMomentLifting.Triple
open scoped InnerProductSpace ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]

private def move (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {x y : E} (h : ‖x‖ = ‖y‖) : E ≃ₗᵢ[𝕜] E :=
  unitary.linearIsometryEquiv (Haar.rotation 𝕜 h)

private theorem moves {x y : E} (h : ‖x‖ = ‖y‖) : move 𝕜 h x = y :=
  Haar.rotation_self h

private theorem fixes {x y z : E} (h : ‖x‖ = ‖y‖) (e : ⟪z,x⟫_𝕜 = ⟪z,y⟫_𝕜) :
    move 𝕜 h z = z := by
  change (Haar.rotation 𝕜 h).val z = z
  rw [Haar.rotation_apply,inner_sub_left,← inner_conj_symm x z,← inner_conj_symm y z,e]
  simp

theorem transport {x y z a b c : E} (hx : ‖a‖ = ‖x‖) (hy : ‖b‖ = ‖y‖) (hz : ‖c‖ = ‖z‖)
    (hxy : ⟪a,b⟫_𝕜 = ⟪x,y⟫_𝕜) (hxz : ⟪a,c⟫_𝕜 = ⟪x,z⟫_𝕜)
    (hyz : ⟪b,c⟫_𝕜 = ⟪y,z⟫_𝕜) :
    ∃ T : E ≃ₗᵢ[𝕜] E, T a = x ∧ T b = y ∧ T c = z := by
  let U := move 𝕜 hx
  have ua : U a = x := moves hx
  have hb := (U.norm_map b).trans hy
  let V := move 𝕜 hb
  have vb : V (U b) = y := moves hb
  have vx : V x = x := fixes hb (by rw [← ua,U.inner_map_map,hxy,ua])
  have hc := (V.norm_map (U c)).trans ((U.norm_map c).trans hz)
  let W := move 𝕜 hc
  have wx : W x = x := fixes hc (by
    calc
      _ = ⟪V (U a),V (U c)⟫_𝕜 := by rw [ua,vx]
      _ = _ := by rw [V.inner_map_map,U.inner_map_map,hxz])
  have wy : W y = y := fixes hc (by rw [← vb,V.inner_map_map,U.inner_map_map,hyz,vb])
  refine ⟨(U.trans V).trans W,?_,?_,moves hc⟩
  · change W (V (U a)) = x
    rw [ua,vx,wx]
  · change W (V (U b)) = y
    rw [vb,wy]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem factors (z : 𝕜) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*b = ‖z‖^2) :
    ∃ u v : 𝕜, ‖u‖^2 = a ∧ ‖v‖^2 = b ∧ conj u * v = z := by
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_mul] at h
    have hz : z = 0 := norm_eq_zero.mp (by nlinarith)
    exact ⟨0,↑(Real.sqrt b),by simp [← e],by simp [Real.sq_sqrt hb],by simp [hz]⟩
  let u : 𝕜 := ↑(Real.sqrt a)
  have hu : ‖u‖^2 = a := by simp [u,Real.sq_sqrt ha]
  have hn : u ≠ 0 := by intro h'; simp [h'] at hu; linarith
  refine ⟨u,z/u,hu,?_,?_⟩
  · rw [norm_div,div_pow,hu,← h,mul_div_cancel_left₀ _ e.ne']
  · rw [show conj u = u by simp [u],mul_div_cancel₀ _ hn]

end ProjectiveMomentLifting.Triple
