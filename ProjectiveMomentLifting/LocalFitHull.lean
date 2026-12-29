import ProjectiveMomentLifting.Discretization
import ProjectiveMomentLifting.Positive
import Mathlib.Analysis.RCLike.Lemmas

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open scoped InnerProductSpace Classical
open Positive Module

variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

lemma reduce_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (z : ι → V) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : 0 < ∑ i, p i) :
    ∃ (n : ℕ) (j : Fin n → ι) (w : Fin n → ℝ), n ≤ finrank ℝ V + 1 ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i • z (j i)) = ∑ i, p i • z i := by
  let m := ∑ i, p i
  let a := fun i => p i / m
  have ha : (∑ i, a i) = 1 := by
    unfold a
    rw [← Finset.sum_div, div_self hs.ne']
  have hv : (∑ i, a i • z i) ∈ convexHull ℝ (Set.range z) :=
    mem_convexHull_of_exists_fintype a z (fun i => div_nonneg (hp i) hs.le) ha
      (fun i => Set.mem_range_self i) rfl
  rw [Discretization.hull] at hv
  obtain ⟨n,hn,⟨w,y⟩,hy⟩ := Set.mem_iUnion₂.mp hv
  choose j hj using fun i => (y i).property
  refine ⟨n,j,fun i => m * w.val i,hn,fun i => mul_nonneg hs.le (w.property.1 i),?_⟩
  simp_rw [hj, mul_smul, ← Finset.smul_sum]
  change m • Discretization.barycenter _ _ (w,y) = _
  rw [hy,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,mul_div_cancel₀ _ hs.ne']

lemma resolution_mass (x : ι → E) (p : ι → ℝ) (hx : ∀ i, ‖x i‖ = 1)
    (hr : ∀ y : E, ∑ i, p i * ‖⟪x i, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2) :
    ∑ i, p i = (finrank 𝕜 E : ℝ) := by
  let u := stdOrthonormalBasis 𝕜 E
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hr (u i))
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.mul_sum, norm_inner_symm (𝕜 := 𝕜) (x _), u.sum_sq_norm_inner,
    hx,u.norm_eq_one] at h
  simpa using h

set_option maxHeartbeats 800000 in
lemma reduce_resolution (g : E → ℝ) (x : ι → E) (p : ι → ℝ)
    (hd : 0 < finrank 𝕜 E) (hx : ∀ i, ‖x i‖ = 1) (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ y : E, ∑ i, p i * ‖⟪x i, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2) :
    ∃ (n : ℕ) (v : Fin n → E) (w : Fin n → ℝ), n ≤ 2 * (finrank 𝕜 E)^2 + 2 ∧
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 ≤ w i) ∧
      (∀ y : E, ∑ i, w i * ‖⟪v i, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2) ∧
      ∑ i, w i * g (v i) = ∑ i, p i * g (x i) := by
  letI := NormedSpace.restrictScalars ℝ 𝕜 (E →L[𝕜] E)
  letI := FiniteDimensional.trans ℝ 𝕜 (E →L[𝕜] E)
  let A := fun i => (innerSL 𝕜 (x i)).smulRight (x i)
  have hs : 0 < ∑ i, p i := by rw [resolution_mass x p hx hr]; positivity
  obtain ⟨n,j,w,hn,hw,he⟩ := reduce_sum (fun i => (A i,g (x i))) p hp hs
  refine ⟨n,x ∘ j,w,hn.trans ?_,fun i => hx _,hw,?_,?_⟩
  · rw [finrank_prod,finrank_self, ← finrank_mul_finrank ℝ 𝕜,
      ← (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := E)).finrank_eq,
      finrank_linearMap, ← sq, add_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (RCLike.finrank_le_two 𝕜)) _
  · have h := congrArg Prod.fst he
    simp only [Prod.fst_sum,Prod.smul_fst] at h
    have heq : diagonal (𝕜 := 𝕜) (x ∘ j) w = diagonal (𝕜 := 𝕜) x p := h
    intro y
    rw [← quad_diagonal,heq,quad_diagonal,hr]
  · have h := congrArg Prod.snd he
    simpa only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,Function.comp_apply] using h

end ProjectiveMomentLifting.LocalFit
