import ProjectiveMomentLifting.MovingDiagonal
import ProjectiveMomentLifting.MovingAverage
import ProjectiveMomentLifting.RadialCubature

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
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory
namespace Grid
variable {b c} {n : ℕ} {ψ : ℝ → ℝ} {u a T r m ε B M : ℝ}
    (g : Grid b c n ψ u T m ε) (h : Params p.d ψ u a T r)


include g h in
theorem estimate (had : admissible b c B) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    T*threshold p.d+r+a*(-1-m) ≤ B*T+(B+2*(B*(T+1))+1)*ε := by
  obtain ⟨hb,R',hr'⟩ := had
  let R : lawspace Q →ₗ[ℝ] Dual (F Y) :=
    (lawspace (Selection.constants Y)).subtype.comp R'
  have hr : ∀ σ : lawspace Q, ‖R σ‖ ≤ B*‖σ.val‖ := fun σ => (hr' σ).1
  have hs : ∀ (σ : lawspace Q) (f : F X), R σ (score (p := p) c f) = σ.val f := fun σ => (hr' σ).2.2
  let P (i) := g.packet h (g.x i)
  let A (i j) := K p.d n (H (g.x i) (g.x j))
  let f (i) := h.raw c (g.x i) (((p.d:ℝ)-1)/2)
  let v (i) := h.raw c (g.x i) (p.d*u)
  have hm : ∀ j i, ‖R ((P j).input i)‖ ≤ B*(T+1) :=
    fun j => g.boundR h R hb hr he' (g.x j)
  exact average P R hb hr hm g.w A f v g.pos g.mass
    (fun i j => congrArg (K p.d n) (Radial.height_symm (𝕜 := 𝕜) (g.x i).val (g.x j).val))
    (fun i => g.reproduce _) (fun i => g.price _)
    (fun i => h.unit_raw b c _) (fun i => g.center h _ _ he)
    (fun i => g.lower h R hs _ (hm i))

end Grid

theorem strict (n : ℕ) (hn : n = 1 ∨ n = 2)
    (shape : GammaRatio.shape 𝕜 = 1/(n:ℝ)) (q : ℝ)
    (feasible : ∃ B, admissible b c B)
    (cert : ∃ (ψ : ℝ → ℝ) (a r : ℝ),
      let μ := Beta.base p.d (1/(n:ℝ))
      let u := ∫ t, ψ t ∂μ
      let T := 1+(∫ t, |K p.d n t| ∂μ)
      let m := ∫ t, K p.d n t * ψ t ∂μ
      Params p.d ψ u a T r ∧ q*T < T*threshold p.d+r+a*(-1-m)) :
    q < optimal b c := by
  obtain ⟨ψ,a,r,h,hq⟩ := cert
  let μ := Beta.base p.d (1/(n:ℝ))
  let u := ∫ t, ψ t ∂μ
  let T := 1+(∫ t, |K p.d n t| ∂μ)
  let m := ∫ t, K p.d n t * ψ t ∂μ
  let D := T*threshold p.d+r+a*(-1-m)
  have ht : 0 < T := h.pos
  apply lt_of_lt_of_le ((lt_div_iff₀ ht).mpr (show q*T < D from hq))
  apply le_csInf feasible
  intro B hB
  apply (div_le_iff₀ ht).mpr
  let C := B+2*(B*(T+1))+1
  have hb : 0 ≤ B := hB.1
  have hc : 0 < C := by unfold C;positivity
  by_contra! bad
  let ε := min 1 ((D-B*T)/(2*C))
  have he : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr bad) (by positivity))
  obtain ⟨k,x,w,hw,hw',hy⟩ := cubature b c n hn shape ψ h.shape.continuous ε he
  let g : Grid b c n ψ u T m ε :=
    ⟨k,x,w,hw,hw',fun y => (hy y).1,fun y => (hy y).2.1,
      fun y => by rw [show T-1 = ∫ t, |K p.d n t| ∂μ by unfold T;ring];exact (hy y).2.2.1,
      fun y => (hy y).2.2.2.1,fun y => (hy y).2.2.2.2⟩
  have h₁ : D ≤ B*T+C*ε := g.estimate h hB he.le (min_le_left _ _)
  have h₂ : ε * (2*C) ≤ D-B*T := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith only [bad,h₁,h₂]

end ProjectiveMomentLifting.Moving
