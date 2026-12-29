import ProjectiveMomentLifting.EqualMean
import ProjectiveMomentLifting.EqualPairs

/-! Each ordered pair of distinct basis vectors contributes four rays.
Moving the weights in one row transfers mass along precisely one
centered projection. The other rows balance the constant contribution. -/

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

set_option maxHeartbeats 600000

theorem row (c : OrthonormalBasis (Fin p.d) 𝕜 E) (i : Fin p.d)
    (r : ℝ) (hr : |r| < 1/2) :
    Block (proj b) (centered b) ((p.d - 1)*4)
      ((2*(p.d:ℝ)-4 + (p.d:ℝ)*r) • centered b (axis c i)) := by
  let s := Finset.univ.erase i
  let v := fun j => centered b (axis c j)
  let f := fun j => (2+r) • v i + (2-r) • v j
  have h (j) (hj : j ∈ s) : Block (proj b) (centered b) 4 (f j) :=
    quartet b (axis c i) (axis c j) (c.inner_eq_zero (Finset.mem_erase.mp hj).1.symm) _ hr
  have hc : s.card = p.d - 1 := by simp [s]
  have he : ∑ j ∈ s, f j = (2*(p.d:ℝ)-4 + (p.d:ℝ)*r) • v i := by
    unfold s f
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, show ∑ j, v j = 0 from sum_centered b c, smul_zero]
    module
  have hm := blockSum s f h
  rw [hc,he] at hm
  exact hm

theorem single (x : U) (t : ℝ) (ht : |t| < 1) :
    Block (proj b) (centered b) (p.d * ((p.d - 1)*4)) (t • centered b x) := by
  obtain ⟨c,m,hm⟩ := extend b x
  have hx : axis c m = x := Subtype.ext hm
  have hd : (3 : ℝ) ≤ p.d := by exact_mod_cast dimBound p
  have hp : 0 < (p.d:ℝ) := by linarith
  let v := fun i => centered b (axis c i)
  let f := fun i => (2*(p.d:ℝ)-4) • v i + if i = m then t • v i else 0
  have h (i) (_ : i ∈ Finset.univ) :
      Block (proj b) (centered b) ((p.d - 1)*4) (f i) := by
    by_cases hi : i = m
    · have hu : |t/(p.d:ℝ)| < 1/2 := by
        rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
        linarith
      have hh := row b c i _ hu
      rw [mul_div_cancel₀ _ hp.ne', add_smul] at hh
      simpa only [f,hi,if_true,v] using hh
    · simpa only [f, if_neg hi, v, mul_zero, add_zero] using
        row b c i 0 (by norm_num)
  have he : ∑ i, f i = t • centered b x := by
    unfold f v
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_centered, smul_zero, zero_add]
    simp [hx]
  have hb := blockSum Finset.univ f h
  rw [Finset.card_univ,Fintype.card_fin,he] at hb
  exact hb

theorem correction :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ z ∈ Submodule.span ℝ (range (centered b)),
      ‖z‖ < δ → ∀ s : Finset Z, ∃ y : Fin k → U,
        Function.Injective (proj b ∘ y) ∧ (∀ i, proj b (y i) ∉ s) ∧
        ∑ i, centered b (y i) = z := by
  letI := FiniteDimensional.trans ℝ 𝕜 E
  exact blockRadius (single b)

end ProjectiveMomentLifting.Equal
