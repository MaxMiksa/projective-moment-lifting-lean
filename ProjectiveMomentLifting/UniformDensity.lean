import ProjectiveMomentLifting.UniformPackets
import ProjectiveMomentLifting.EqualReserve
import ProjectiveMomentLifting.UniformFrame

/-! Weak approximation with exact moment, equal weights and no repeated lines. -/
noncomputable section
namespace ProjectiveMomentLifting.UniformFrame
open Realized Kernels MeasureTheory Coordinates Anchor Grouped Measured Equal Families
open scoped Haar InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "U" => Coordinates.Unit E
local notation "ip" => @inner 𝕜 E _

theorem regular {n : ℕ} {x : Fin n → U} (hx : Function.Injective (proj b ∘ x))
    {r : ℝ} (hr : 0 < r) : Regular 𝕜 (fun i => scaled (𝕜 := 𝕜) r (x i)) := by
  have h (i) : scaled (𝕜 := 𝕜) r (x i) ≠ 0 := by
    intro e
    have ht := scaled_norm (𝕜 := 𝕜) hr.le (x i)
    rw [e,norm_zero] at ht
    linarith
  refine ⟨h,fun i j => by simp [scaled,norm_smul,norm_vec],?_⟩
  intro i j a ha he
  have he' (i) : normalized b (scaled (𝕜 := 𝕜) r (x i)) = proj b (x i) :=
    (normalized_smul b _ _ (by simp [(Real.sqrt_pos.mpr hr).ne'] :
      (Real.sqrt r : 𝕜) ≠ 0)).trans (normalized_unit b _)
  apply hx
  simp only [Function.comp_apply,← he',he,normalized_smul b _ a ha]

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

theorem frame_of_sum {n : ℕ} (hn : 0 < n) (x : Fin n → U) (he : ∑ i, centered b (x i) = 0) :
    Simplex.IsParseval 𝕜 (fun i => scaled (𝕜 := 𝕜) (p.d/n) (x i)) := by
  intro y
  have hd' : 0 < (p.d:ℝ) := by exact_mod_cast hd p
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [centered,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,sub_eq_zero] at he
  have h₁ : ∑ i, ip (vec (x i)) y • vec (x i) = ((n:ℝ)*(p.d:ℝ)⁻¹) • y := by
    simp_rw [← evaluate_proj b,evaluate]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum,← Finset.sum_apply,he]
    simp only [Pi.smul_apply,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    simp_rw [smul_comm (b.repr y _),← Finset.smul_sum,b.sum_repr]
  have h₂ := congrArg (fun z => RCLike.re (ip y z)) h₁
  have scale (r : ℝ) : r • y = (r:𝕜) • y := by
    simpa using (smul_assoc r (1:𝕜) y).symm
  simp only [inner_sum,map_sum,inner_smul_right,scale,
    RCLike.re_ofReal_mul,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re] at h₂
  have aux (z : E) : RCLike.re (ip z y * ip y z) = ‖ip z y‖^2 := by
    rw [← inner_conj_symm (𝕜 := 𝕜) y z,RCLike.mul_conj,← RCLike.ofReal_pow,RCLike.ofReal_re]
  simp_rw [aux] at h₂
  convert hasSum_fintype (fun i => ‖ip (scaled (𝕜 := 𝕜) (p.d/n) (x i)) y‖^2) using 1
  symm
  simp only [scaled,inner_smul_left,norm_mul,RCLike.norm_conj,RCLike.norm_ofReal,
    mul_pow,sq_abs,Real.sq_sqrt (show 0 ≤ (p.d:ℝ)/n by positivity),← Finset.mul_sum,h₂]
  field_simp <;> ring

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem weak_density
    (a : Iso p.d (feature b)) {g : U → W} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → U), 0 < n ∧ Function.Injective (proj b ∘ x) ∧
      (∃ a' : Iso p.d (feature b), a'.law = empirical x) ∧
      Simplex.IsParseval 𝕜 (fun i => scaled (𝕜 := 𝕜) (p.d/n) (x i)) ∧
      ‖(∑ i, g (x i)) - (n:ℝ) • (∫ z, g z ∂a.law)‖ < n*ε := by
  letI := compact_unit b
  letI := FiniteDimensional.trans ℝ 𝕜 E
  let l := ∫ z, g z ∂a.law
  have hi := hg.integrable_of_hasCompactSupport (μ := a.law) (HasCompactSupport.of_compactSpace _)
  have hz : ∫ z, g z - l ∂a.law = 0 := by
    rw [integral_sub hi (integrable_const _),integral_const]
    simp [l]
  obtain ⟨n,x,hn,hx,he,ha⟩ := UniformPackets.approximate a.law (fresh b)
    (continuous_centered b) (centered_mean b a) (correction b) (hg.sub continuous_const) hz hε
  refine ⟨n,x,hn,hx,⟨ofCentered b hn x he,rfl⟩,frame_of_sum b hn x he,?_⟩
  simpa [Finset.sum_sub_distrib,Nat.cast_smul_eq_nsmul,l] using ha

end ProjectiveMomentLifting.UniformFrame
