import ProjectiveMomentLifting.PlaneMomentsSegmentCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "G" => unitary (E →L[𝕜] E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem frame_transport {x w y z : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪x,w⟫_𝕜 = 0) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (ho' : ⟪y,z⟫_𝕜 = 0) :
    ∃ u : G, u.val x = y ∧ u.val w = z := by
  let U := rotation 𝕜 (hx.trans hy.symm)
  have eu : U.val x = y := rotation_self _
  have h : ‖U.val w‖ = ‖z‖ := (unitary.norm_map _ _).trans (hw.trans hz.symm)
  let V := rotation 𝕜 h
  have ev : V.val (U.val w) = z := rotation_self _
  have ey : V.val y = y := by
    have e : ⟪y,U.val w⟫_𝕜 = 0 := by rw [← eu,unitary.inner_map_map,ho]
    have h0 : ⟪U.val w - z,y⟫_𝕜 = 0 := by
      rw [← inner_conj_symm,inner_sub_right,e,ho',sub_self,map_zero]
    unfold V
    rw [rotation_apply,h0,zero_div,zero_smul,sub_zero]
  refine ⟨V*U,?_,ev⟩
  change V.val (U.val x) = y
  rw [eu,ey]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_frame {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫_𝕜 = 0)
    (s : ℝ) :
    ‖point 𝕜 x w s‖ = 1 ∧ ‖speed 𝕜 x w s‖ = 1 ∧
    ⟪point 𝕜 x w s,speed 𝕜 x w s⟫_𝕜 = 0 := by
  have ho' : ⟪w,x⟫_𝕜 = 0 := inner_eq_zero_symm.mp ho
  have h₁ : ‖point 𝕜 x w s‖^2 = 1 := by
    rw [point,norm_add_sq (𝕜 := 𝕜),inner_smul_left,inner_smul_right,ho]
    simp [norm_smul,hx,hw,Real.cos_sq_add_sin_sq]
  have h₂ : ‖speed 𝕜 x w s‖^2 = 1 := by
    rw [speed,norm_sub_sq (𝕜 := 𝕜),inner_smul_left,inner_smul_right,ho']
    simp [norm_smul,hx,hw,Real.cos_sq_add_sin_sq]
  refine ⟨by nlinarith [norm_nonneg (point 𝕜 x w s)],
    by nlinarith [norm_nonneg (speed 𝕜 x w s)],?_⟩
  simp [point,speed,inner_add_left,inner_sub_right,inner_smul_left,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hx,hw,ho,ho',mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
theorem latitude_fourth {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫_𝕜 = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) {z : E} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/2 ∧
      (∫ u : G, (f (u.val x) - f (u.val z))^4 ∂uniform G) =
        ∫ u : G, (f (u.val x) - f (u.val (point 𝕜 x w θ)))^4 ∂uniform G := by
  let F := fun y => ∫ u : G, (f (u.val x) - f (u.val y))^4 ∂uniform G
  have hphase : Phase F 𝕜 := by
    intro c hc y
    unfold F
    simp_rw [map_smul,hp c hc]
  have hav (y) : average 𝕜 x F y = F y := by
    have he (v : fixer 𝕜 x) : F (v.val.val y) = F y := by
      unfold F
      conv_rhs =>
        rw [← integral_mul_right_eq_self (μ := uniform G)
          (fun u : G => (f (u.val x) - f (u.val y))^4) v.val]
      apply integral_congr_ae
      filter_upwards with u
      change _ = (f (u.val (v.val.val x)) - f (u.val (v.val.val y)))^4
      rw [show v.val.val x = x from v.property]
    unfold Haar.average
    simp_rw [he]
    simp
  let θ := Real.arccos ‖⟪x,z⟫_𝕜‖
  refine ⟨θ,Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (norm_nonneg _),?_⟩
  have hle := norm_inner_le_norm (𝕜 := 𝕜) x z
  rw [hx,hz,one_mul] at hle
  have he : Real.cos θ = ‖⟪x,z⟫_𝕜‖ :=
    Real.cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (norm_nonneg _)) hle
  have hh : ‖⟪x,z⟫_𝕜‖^2 = ‖⟪x,point 𝕜 x w θ⟫_𝕜‖^2 := by
    simp [point,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hx,ho,he]
  change F z = F (point 𝕜 x w θ)
  rw [← hav z,← hav (point 𝕜 x w θ)]
  exact same_latitude x hphase (hz.trans (arc_frame hx hw ho θ).1.symm) hh

end ProjectiveMomentLifting.PlaneMoments
