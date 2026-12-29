import ProjectiveMomentLifting.MovingGrid
import ProjectiveMomentLifting.MovingTests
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
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 220000

namespace Grid
variable {b c} {n : ℕ} {ψ : ℝ → ℝ} {u a T r m ε B M : ℝ}
    (g : Grid b c n ψ u T m ε) (h : Params p.d ψ u a T r)

include g h in
theorem center (x : X) (t : ℝ) (he : 0 ≤ ε) :
    ‖h.raw c x t - ∑ i, g.coeff x i • h.raw c (g.x i) t -
      h.raw c x (p.d*u)‖ ≤ ε := by
  apply uniform_bound _ he
  intro y
  let S (v : X) := ∑ j, ψ (H v (ray c j y))
  have hx : value (∑ i, g.coeff x i • h.raw c (g.x i) t) y =
      a*((∑ i, g.coeff x i * S (g.x i))-t) := by
    change (tests Y).eval y _ = _
    rw [map_sum]
    calc
      _ = ∑ i, (a*(g.coeff x i * S (g.x i))-a*t*g.coeff x i) := by
        apply Finset.sum_congr rfl
        intro i _
        change g.coeff x i * value (h.raw c (g.x i) t) y = _
        rw [h.eval_raw]
        unfold S
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
          show ∑ i, g.coeff x i = 1 from g.exactOne x]
        ring
  change ‖value (h.raw c x t) y - value _ y - value (h.raw c x (p.d*u)) y‖ ≤ ε
  rw [hx,h.eval_raw,h.eval_raw,Real.norm_eq_abs]
  have e : |(∑ i, g.coeff x i * S (g.x i))-p.d*u| ≤ ε := g.cancel x y
  change |a*(S x-t)-_ - a*(S x-p.d*u)| ≤ ε
  convert (mul_le_of_le_one_left (abs_nonneg _) h.small).trans e using 1
  rw [← abs_mul,← abs_neg (a*_)]
  congr 1
  ring

end Grid

end ProjectiveMomentLifting.Moving
