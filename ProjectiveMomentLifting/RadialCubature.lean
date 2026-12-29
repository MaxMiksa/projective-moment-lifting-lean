import ProjectiveMomentLifting.RadialExact
import ProjectiveMomentLifting.RadialFamily
noncomputable section
namespace ProjectiveMomentLifting.Radial
open MeasureTheory Haar Grouped ProjectiveModel Borel
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
local notation "G" => unitary (E →L[𝕜] E)
local notation "ip" => @inner 𝕜 E _

include b in
theorem cubature (n : ℕ) (hn : n = 1 ∨ n = 2)
    (shape : GammaRatio.shape 𝕜 = 1/(n:ℝ)) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (k : ℕ) (x : Fin k → X) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ y : X,
      (∑ i, w i * K p.d n (H y (x i))) = 1 ∧
      (∀ j, (∑ i, w i * K p.d n (H y (x i)) * value (feature b c j) (x i)) =
        value (feature b c j) y) ∧
      |(∑ i, w i * |K p.d n (H y (x i))|) -
        ∫ t, |K p.d n t| ∂Beta.base p.d (1/(n:ℝ))| ≤ ε ∧
      (∀ z : Y, |(∑ i, w i * K p.d n (H y (x i)) *
        (∑ l, ψ (H (x i) (ray c l z)))) -
        (p.d:ℝ) * ∫ t, ψ t ∂Beta.base p.d (1/(n:ℝ))| ≤ ε) ∧
      |(∑ i, w i * K p.d n (H y (x i)) * ψ (H y (x i))) -
        ∫ t, K p.d n t * ψ t ∂Beta.base p.d (1/(n:ℝ))| ≤ ε := by
  have hd := dim_gt p
  have hp : 0 < (p.d:ℝ) := zero_lt_one.trans hd
  have he' : ε/(p.d:ℝ) ≤ ε := div_le_self he.le hd.le
  obtain ⟨S,hS,abs_mem,prod_mem⟩ := kernel_family c p.d n hψ
  have hc (j : Index p × Index p) : Continuous (pairs b c j) :=
    (test_cont b c j.1).mul (test_cont b c j.2)
  obtain ⟨k,x,w,hw,hs,eq,hq⟩ := net (uniform G) (pairs b c) hc hS (div_pos he hp)
  refine ⟨k,fun i => node c (x i),w,hw,hs,fun y => ?_⟩
  have a := reproduce_features b c (x := x) (w := w) eq hn shape y
  have hy := unit c y
  refine ⟨a.1,a.2,?_,?_,?_⟩
  · simp_rw [node_h]
    have e : (∫ u : G, |K p.d n (h c y.val u)| ∂uniform G) =
        ∫ t, |K p.d n t| ∂Beta.base p.d (1/(n:ℝ)) :=
      marginal b c shape hy (K_cont p.d n).abs
    rw [← e]
    exact (hq _ (abs_mem _ hy)).trans he'
  · intro z
    simp_rw [node_h,frame_h]
    rw [← trace_exchange b c shape hψ hy z]
    exact frame_error c x w y.val z ε (fun j => hq _ (prod_mem _ _ hy (z.property.1 j)))
  · simp_rw [node_h,mul_assoc]
    have e : (∫ u : G, K p.d n (h c y.val u)*ψ (h c y.val u) ∂uniform G) =
        ∫ t, K p.d n t*ψ t ∂Beta.base p.d (1/(n:ℝ)) :=
      marginal b c shape hy ((K_cont p.d n).mul hψ)
    rw [← e]
    exact (hq _ (prod_mem _ _ hy hy)).trans he'
