import ProjectiveMomentLifting.EqualMean

noncomputable section
namespace ProjectiveMomentLifting.Equal
open Coordinates Anchor Grouped
open Set Filter Topology
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "U" => Coordinates.Unit E
local notation "Z" => (Fin p.d → E)

local notation "ip" => @inner 𝕜 E _

open MeasureTheory Kernels Measured

theorem sum_overlap {n : ℕ} (x : Fin n → U) (hx : ∑ i, centered b (x i) = 0)
    (y : U) : ∑ i, overlap (feature b) (x i) y = (n:ℝ) * (p.d:ℝ)⁻¹ := by
  have h := congrArg (pairing (𝕜 := 𝕜) (proj b y)) hx
  rw [map_sum, map_zero] at h
  simp_rw [pairing_centered] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_eq_zero] at h
  apply RCLike.ofReal_injective (K := 𝕜)
  simpa using h

def ofCentered {n : ℕ} (hn : 0 < n) (x : Fin n → U)
    (hx : ∑ i, centered b (x i) = 0) : Iso p.d (feature b) where
  law := empirical x
  prob := empirical_probability hn _
  moment y := by
    have hd : (p.d : ℝ) ≠ 0 := by exact_mod_cast (by have := dimBound p; omega : p.d ≠ 0)
    apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')
    rw [mul_left_comm, empirical_eval hn x (measurable_overlap _ _), sum_overlap b x hx,
      mul_left_comm, mul_inv_cancel₀ hd]

end ProjectiveMomentLifting.Equal
