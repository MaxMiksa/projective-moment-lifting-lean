import ProjectiveMomentLifting.UniformDensity
import ProjectiveMomentLifting.ProjectiveCost

/-! Restricting to equal norms and distinct rays leaves the sharp constant
unchanged. Approximation is used only on the continuous side of duality. -/
noncomputable section
namespace ProjectiveMomentLifting.UniformFrame
open Anchor ProjectiveCost Simplex
open MeasureTheory Realized Measured Coordinates Grouped Borel
open scoped Haar ComplexConjugate BoundedContinuousFunction
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "U" => Coordinates.Unit E
local notation "A" => unitary (E →L[𝕜] E)
local notation "Z" => (Fin p.d → E)
local notation "ip" => @inner 𝕜 E _

variable [MeasurableSpace E] [BorelSpace E]


variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

theorem discrete {C : ℝ} (ht : Target 𝕜 E p.d C) (hc : 0 ≤ C)
    (a : Iso p.d (feature b)) (f : Z →ᵇ ℝ) :
    |(p.d:ℝ) * ∫ z, f z ∂law b a| ≤ C * ‖Prices.columnSum (frame b) (frame_cont b) f‖ := by
  letI := FiniteDimensional.proper 𝕜 E
  let g := f ∘ normalized b
  have hm : @Measurable _ ℝ (borel E) _ g := by
    rw [← BorelSpace.measurable_eq]
    exact f.continuous.measurable.comp (normalized_meas b)
  have hs (x : E) (z : 𝕜) (hz : z ≠ 0) : g (z • x) = g x := by
    simp only [g,Function.comp_apply,normalized_smul b x z hz]
  have hb (x : E) : |g x| ≤ ‖f‖ :=
    (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _)
  have hu (c : OrthonormalBasis (Fin p.d) 𝕜 E) :
      |∑ i, g (c i)| ≤ ‖Prices.columnSum (frame b) (frame_cont b) f‖ := by
    obtain ⟨u,he⟩ := all_columns b c
    simp_rw [← he,g,Function.comp_apply,Anchor.normalized_unit]
    exact (Real.norm_eq_abs _).symm.trans_le
      ((Prices.columnSum (frame b) (frame_cont b) f).norm_coe_le_norm u)
  rw [law_eval b a f.continuous.measurable]
  have hd' : 0 < (p.d:ℝ) := by exact_mod_cast hd p
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,x,hn,hx,_,hv,he⟩ := weak_density b a (f.continuous.comp (proj_cont b))
    (div_pos hε hd')
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (p.d:ℝ)/n := by positivity
  have h := signed ht hc (hd p) g hm hs hb hu b _ hv (regular b hx hp)
  have eq (i) : g (Families.scaled (𝕜 := 𝕜) (p.d/n) (x i)) = f (proj b (x i)) := by
    rw [Families.scaled,hs _ _ (by exact_mod_cast (Real.sqrt_pos.mpr hp).ne')]
    simp [g,Anchor.normalized_unit]
  simp_rw [eq,Families.scaled_norm hp.le] at h
  rw [← Finset.mul_sum] at h
  simp only [Function.comp_apply,smul_eq_mul,Real.norm_eq_abs] at he
  have h' := mul_le_mul_of_nonneg_left he.le hp.le
  rw [← abs_of_pos hp,← abs_mul,mul_sub,← mul_assoc _ (n:ℝ),div_mul_cancel₀ _ hn'.ne',abs_of_pos hp] at h'
  have he' : (p.d:ℝ)/n*(n*(ε/p.d)) = ε := by field_simp;ring
  rw [he'] at h'
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

theorem budget_of_target {C : ℝ} (ht : Target 𝕜 E p.d C) (hc : 0 ≤ C)
    (u : A) (a : Iso p.d (feature b)) : budget b u a ((C+1)/p.d) := by
  letI := FiniteDimensional.proper 𝕜 E
  have hd' : 0 < (p.d:ℝ) := by exact_mod_cast hd p
  apply Prices.existence _ _ _ (frame_cont b) (by positivity)
  intro f
  let R := ‖Prices.columnSum (frame b) (frame_cont b) f‖
  have h := discrete b ht hc a f
  have k : |(p.d:ℝ) * ∫ z, f z ∂law b (base (columns b) u)| ≤ R := by
    rw [base_eval b u f.continuous.measurable]
    exact (Real.norm_eq_abs _).symm.trans_le
      ((Prices.columnSum (frame b) (frame_cont b) f).norm_coe_le_norm u)
  change |(∫ z, f z ∂law b a) - ∫ z, f z ∂law b (base (columns b) u)| ≤ _ * R
  rw [div_mul_eq_mul_div,le_div_iff₀ hd',mul_comm]
  rw [← abs_of_pos hd',← abs_mul,mul_sub]
  exact (abs_sub _ _).trans ((add_le_add h k).trans_eq (by unfold R;ring))


omit [MeasurableSpace E] [BorelSpace E] in
theorem criterion {C : ℝ} (hc : 0 ≤ C) (ht : Target 𝕜 E p.d C) :
    (p.d:ℝ)*iso b-1 ≤ C := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have h := (optimal b 1 (budget_of_target b ht hc 1)).2.1
  change iso b ≤ _ at h
  rw [le_div_iff₀ (by exact_mod_cast hd p : 0 < (p.d:ℝ))] at h
  linarith

section
variable {d : ℕ} {G : ℝ}

theorem equivalent (𝕜 : Type*) [RCLike 𝕜] (hd : 3 ≤ d)
    (he : Extrema.gamma 𝕜 d = (((d:ℝ)*iso (p := index hd) (Simplex.basis 𝕜 d)-1 : ℝ) : EReal))
    (hg : 0 ≤ G) :
    Target 𝕜 (plane 𝕜 d) d G ↔ Extrema.gamma 𝕜 d ≤ (G : EReal) := by
  constructor
  · intro ht
    rw [he,EReal.coe_le_coe_iff]
    exact criterion (p := index hd) (Simplex.basis 𝕜 d) hg ht
  · intro h f η n v hm hp hs hη hl hv _
    exact Ratio.target h f η v hm hp hs hη hl hv

theorem real (hd : 3 ≤ d) (hg : 0 ≤ G) :
    Target ℝ (plane ℝ d) d G ↔ Extrema.gamma ℝ d ≤ (G : EReal) :=
  equivalent ℝ hd (ProjectiveCost.real hd _) hg

theorem complex (hd : 3 ≤ d) (hg : 0 ≤ G) :
    Target ℂ (plane ℂ d) d G ↔ Extrema.gamma ℂ d ≤ (G : EReal) :=
  equivalent ℂ hd (ProjectiveCost.complex hd _) hg

end
end ProjectiveMomentLifting.UniformFrame
