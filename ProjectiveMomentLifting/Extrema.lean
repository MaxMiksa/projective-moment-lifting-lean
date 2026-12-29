import ProjectiveMomentLifting.Simplex
import ProjectiveMomentLifting.Finite
import Mathlib.Data.EReal.Basic

noncomputable section
namespace ProjectiveMomentLifting.Extrema
open Simplex
variable (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}

/-- Extended suprema allow a lower bound without assuming finiteness. -/
def quotient (d : ℕ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' Finite.ratios 𝕜 d)

theorem quotient_lower (hd : 3 ≤ d) : ((3/2 : ℝ) : EReal) ≤ quotient 𝕜 d :=
  le_sSup ⟨_,Finite.witness_ratio 𝕜 hd,rfl⟩

def errors (d : ℕ) (f : plane 𝕜 d → ℝ) : Set ℝ :=
  Set.range fun b : OrthonormalBasis (Fin d) 𝕜 (plane 𝕜 d) => |(∑ j, f (b j)) - 1|

def gamma (d : ℕ) : EReal :=
  sSup {r | ∃ (f : plane 𝕜 d → ℝ) (η : ℝ) (ι : Type) (_ : Countable ι) (w : ι → plane 𝕜 d),
    @Measurable _ ℝ (borel (plane 𝕜 d)) _ f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x) ∧
    0 < η ∧ IsLUB (errors 𝕜 d f) η ∧ IsParseval 𝕜 w ∧
    r = ((|(∑' i, ‖w i‖ ^ 2 * f (w i)) - 1| / η : ℝ) : EReal)}

theorem gamma_lower (hd : 3 ≤ d) : ((2*d-1 : ℝ) : EReal) ≤ gamma 𝕜 d := by
  apply le_sSup
  refine ⟨value 𝕜 (vertex 𝕜 d) 1 d, 1, Fin (d+1), inferInstance, vertex 𝕜 d,
    borel_witness 𝕜 hd 1, nonnegative 𝕜 _ zero_lt_one le_rfl d,
    fun x a ha => value_smul 𝕜 _ _ _ x ha, zero_lt_one,
    (basis_max 𝕜 hd zero_lt_one).isLUB, vertex_parseval 𝕜, ?_⟩
  change _ = ((|frameSum 𝕜 (vertex 𝕜 d) 1 d (vertex 𝕜 d) - 1| / 1 : ℝ) : EReal)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  rw [simplex_sum 𝕜 hd, add_sub_cancel_left, div_one, mul_one, abs_of_nonneg (by linarith)]

theorem large_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (he : Module.finrank 𝕜 E = d)
     (hd : 3 ≤ d) {η : ℝ} (hη : 1 ≤ η)
    {f : E → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x)
    (hb : ∀ b : OrthonormalBasis (Fin d) 𝕜 (E), |(∑ j, f (b j))-1| ≤ η)
    {ι : Type*} {w : ι → E} (hw : IsParseval 𝕜 w) :
    |(∑' i, ‖w i‖ ^ 2 * f (w i)) - 1| / η ≤ d + ((d:ℝ)-1)/η := by
  let a : Fin d := ⟨0,by omega⟩
  have point (x : E) (hx : ‖x‖ = 1) : f x ≤ 1 + η := by
    obtain ⟨b,h⟩ := Positive.basis_through (𝕜 := 𝕜) (E := E) (ι := Fin d) (x := x)
      (he.trans (Fintype.card_fin d).symm) a hx
    have le : f (b a) ≤ ∑ j, f (b j) := Finset.single_le_sum
      (f := fun j => f (b j)) (fun j _ => hf _) (Finset.mem_univ a)
    rw [h] at le
    linarith [(abs_le.mp (hb b)).2]
  let g := fun i => ‖w i‖ ^ 2 * f (w i)
  have low (i) : 0 ≤ g i := mul_nonneg (sq_nonneg _) (hf _)
  have up (i) : g i ≤ ‖w i‖ ^ 2 * (1+η) := by
    by_cases hx : w i = 0
    · simp [g,hx]
    have he := point _ (norm_smul_inv_norm (𝕜 := 𝕜) hx)
    rw [hs _ _ (inv_ne_zero (by simp [hx]))] at he
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have ht := (Simplex.trace 𝕜 hw ((stdOrthonormalBasis 𝕜 E).reindex (finCongr he))).mul_right (1+η)
  have hl : 0 ≤ ∑' i, g i := tsum_nonneg low
  have hu := (Summable.of_nonneg_of_le low up ht.summable).tsum_le_tsum up ht.summable
  rw [ht.tsum_eq] at hu
  have hp : 0 < η := by linarith
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  change |(∑' i, g i) - 1| / η ≤ _
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', abs_le]
  constructor <;> nlinarith

end ProjectiveMomentLifting.Extrema
