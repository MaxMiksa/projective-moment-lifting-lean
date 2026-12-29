import ProjectiveMomentLifting.EqualCorrection
import ProjectiveMomentLifting.EqualLaw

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

/-- A single reserve size works uniformly over a bounded set of errors. -/
theorem reserve (R : ℝ) :
    ∃ k : ℕ, ∀ z ∈ Submodule.span ℝ (range (centered b)),
      ‖z‖ ≤ R → Block (proj b) (centered b) k z := by
  obtain ⟨k,δ,hd,hc⟩ := correction b
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (R/δ))
  have hp := lt_of_le_of_lt (le_max_left _ _) hm
  have hr := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  refine ⟨m*k, ?_⟩
  intro z hz hn
  let w := (m:ℝ)⁻¹ • z
  have hw : ‖w‖ < δ := by
    rw [show w = (m:ℝ)⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
      inv_mul_lt_iff₀ hp]
    exact hn.trans_lt hr
  have hb : Block (proj b) (centered b) k w := hc w (Submodule.smul_mem _ _ hz) hw
  have e := blockSum (Finset.univ : Finset (Fin m)) (fun _ => w) (fun _ _ => hb)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, show (m:ℝ) • w = z from smul_inv_smul₀ hp.ne' z] at e
  exact e

end ProjectiveMomentLifting.Equal
