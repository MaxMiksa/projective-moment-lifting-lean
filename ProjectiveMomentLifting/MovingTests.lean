import ProjectiveMomentLifting.MovingPacket
import ProjectiveMomentLifting.RadialGeometry
import ProjectiveMomentLifting.Needle
import ProjectiveMomentLifting.NeedleToll

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel ProjectiveModel Grouped Haar Filter Topology Radial
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d
local notation "Q" => Kernels.momentSpace (feature b c)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

structure Params (d : ℕ) (ψ : ℝ → ℝ) (u a T r : ℝ) : Prop where
  shape : Signal.Shape d ψ
  lo : 0 ≤ u
  hi : u ≤ 1/2
  pos : 0 < T
  cases : (d = 3 ∧ a = -1 ∧ r = a*(1-3*u)) ∨
      (d = 4 ∧ a = 2/3 ∧ r = a*(1-2*u) ∧ 4 ≤ 1.5*T)

namespace Params
variable {ψ : ℝ → ℝ} {u a T r : ℝ} (h : Params p.d ψ u a T r)
include h in
theorem small : |a| ≤ 1 := by
  rcases h.cases with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> norm_num [abs_of_nonneg]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [BorelSpace E] in
theorem rangeH (x y : X) : H x y ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  have h := norm_inner_le_norm (𝕜 := 𝕜) x.val y.val
  rw [unit,unit,one_mul] at h
  exact pow_le_one₀ (norm_nonneg _) h

omit [BorelSpace E] in
include b in
theorem weights (x : X) (y : Y) : ∑ i, H x (ray c i y) = 1 := by
  haveI : Nonempty (Fin p.d) := ⟨⟨0,by have := p.valid;omega⟩⟩
  let w := OrthonormalBasis.mk y.property
    (y.property.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin,← Concrete.dimension b])).ge
  have he (i) : H x (ray c i y) = ‖ip (w i) x.val‖^2 := by
    change height 𝕜 x.val (c.r (y.val i)) = _
    rw [OrbitLaw.section_height c.hs x.val (y.property.1 i),height,norm_inner_symm]
    simp only [w,OrthonormalBasis.coe_mk]
  simp_rw [he]
  rw [w.sum_sq_norm_inner,unit,one_pow]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem measH (x : X) : Measurable (H x) :=
  (height_cont (𝕜 := 𝕜) x.val).measurable.comp
    (measurable_subtype_coe (p := fun z => c.r z = z))

include h in
def wave (x : X) : F X :=
  let C := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) h.shape.continuous.continuousOn
  pack (fun y => ψ (H x y)) (h.shape.continuous.measurable.comp (measH c x))
    C.choose (fun y => C.choose_spec _ (rangeH c x y))

def raw (x : X) (t : ℝ) : F Y :=
  a • (score c (h.wave c x) - t • one Y)

theorem eval_raw (x : X) (t : ℝ) (y : Y) : value (h.raw c x t) y =
    a*((∑ i, ψ (H x (ray c i y))) - t) := by
  change a * (value (score c (h.wave c x)) y - t*1) = _
  rw [score,Kernels.sumMap_eval,mul_one]
  rfl

include b in
theorem unit_raw (x : X) : ‖h.raw c x (((p.d:ℝ)-1)/2)‖ ≤ 1 := by
  apply uniform_bound _ zero_le_one
  intro y
  rw [Real.norm_eq_abs,h.eval_raw]
  exact signal_bound h.shape h.lo h.hi h.pos h.cases _ (fun _ => sq_nonneg _) (weights b c x y)

def extra (r : ℝ) (x : X) : F X :=
  pack (fun y => adjust r (H x y))
    (Measurable.ite (measurableSet_eq_fun (measH c x) measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun (measH c x) measurable_const)
        measurable_const measurable_const))
    |r| (fun _ => by rw [Real.norm_eq_abs];simp only [adjust];split_ifs <;> simp [abs_nonneg])

def probe (x : X) : F X :=
  charge c p.d (valid p) x + T⁻¹ • (a • (h.wave c x - u • one X) - extra c r x)

theorem eval_probe (x y : X) :
    value (h.probe c x) y = spikeVal p.d ψ u a T r (H x y) := by
  change toll p.d (H x y) + T⁻¹ * (a*(ψ (H x y) - u*1)-adjust r (H x y)) = _
  rw [spikeVal,div_eq_inv_mul,mul_one]

theorem prices (x y : X) (hz : H x y ≠ 0) (ho : H x y ≠ 1) :
    T*value (h.probe c x) y = a*(ψ (H x y)-u) := by
  rw [h.eval_probe]
  simp [spikeVal,toll,adjust,hz,ho,mul_div_cancel₀ _ h.pos.ne']

theorem first (x : X) : T*value (h.probe c x) x =
    T*threshold p.d + r + a*(-1-u) := by
  rw [h.eval_probe,show H x x = 1 by simp [H,height,inner_self_eq_norm_sq_to_K,unit]]
  simp only [spikeVal,toll,adjust,if_true,h.shape.one,mul_add,mul_div_cancel₀ _ h.pos.ne']
  ring

end Params

end ProjectiveMomentLifting.Moving
