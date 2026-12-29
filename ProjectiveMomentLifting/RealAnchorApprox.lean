import ProjectiveMomentLifting.RealAnchorDensity

/-! Even symmetrization of the approximating powers and normalization of their axes. -/
noncomputable section
namespace ProjectiveMomentLifting.JointBound
open Set
open scoped RealInnerProductSpace

set_option maxHeartbeats 1500000

namespace LinearPowers

def antipode (y : K) : K :=
  ⟨-(y : Space), by simp [K,Metric.mem_sphere]⟩

def Expansion (g : A) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Space) (n : Fin m → ℕ),
    (∀ i, ‖x i‖ = 1) ∧ ∀ y : K,
    (g y + g (antipode y))/2 = ∑ i, c i * Haar.height ℝ (x i) y ^ (n i)

theorem normalize (x : Space) : ∃ u : Space, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
  by_cases hx : x = 0
  · exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0, by simp [hx]⟩
  · exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx,
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm⟩

theorem single (x : Space) (k : ℕ) : Expansion (lin x ^ k) := by
  obtain ⟨u,hu,hx⟩ := normalize x
  by_cases h : k % 2 = 0
  · let n := k / 2
    have hk : k = 2*n := by unfold n; omega
    refine ⟨1,fun _ => ‖x‖^k,fun _ => u,fun _ => n,fun _ => hu,?_⟩
    intro y
    rw [ContinuousMap.pow_apply, ContinuousMap.pow_apply, Fin.sum_univ_one]
    change (⟪x,(y : Space)⟫ ^ k + ⟪x,-(y : Space)⟫ ^ k)/2 =
      ‖x‖^k * (‖⟪u,(y : Space)⟫‖^2)^n
    have e : ⟪x,(y : Space)⟫ = ‖x‖ * ⟪u,(y : Space)⟫ := by
      conv_lhs => rw [hx, real_inner_smul_left]
    rw [inner_neg_right, e, hk, Real.norm_eq_abs, sq_abs, pow_mul, pow_mul, neg_sq,
      mul_pow, mul_pow, pow_mul]
    ring
  · refine ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),?_⟩
    intro y
    rw [ContinuousMap.pow_apply, ContinuousMap.pow_apply]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    change (⟪x,(y : Space)⟫ ^ k + ⟪x,-(y : Space)⟫ ^ k)/2 = 0
    rw [inner_neg_right, show k = 2*(k/2)+1 by omega, pow_succ, pow_succ,
      pow_mul, pow_mul, neg_sq]
    ring

theorem expand (g : A) (hg : g ∈ P) : Expansion g := by
  change g ∈ Submodule.span ℝ powers at hg
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,n,rfl⟩ := hf
    exact single x n
  | zero =>
    exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨m,c,x,n,hx,he⟩ := hf
    obtain ⟨l,d,z,r,hz,hk⟩ := hg
    refine ⟨m+l, Fin.append c d, Fin.append x z, Fin.append n r, ?_, ?_⟩
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j; rw [Fin.append_left]; exact hx j
      · intro j; rw [Fin.append_right]; exact hz j
    · intro y
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, ContinuousMap.add_apply, ← he y, ← hk y]
      ring
  | smul a f _ hf =>
    obtain ⟨m,c,x,n,hx,he⟩ := hf
    refine ⟨m,fun i => a*c i,x,n,hx,?_⟩
    intro y
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,← he y]
    ring

end LinearPowers

open LinearPowers

theorem powerApprox (f : Space → ℝ) (hf : Continuous f) (he : ∀ x, f (-x) = f x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Space) (n : Fin m → ℕ),
      (∀ i, ‖x i‖ = 1) ∧ ∀ y : Space, ‖y‖ = 1 →
      |f y - ∑ i, c i * Haar.height ℝ (x i) y ^ (n i)| ≤ ε := by
  let F : A := ⟨_,hf.comp continuous_subtype_val⟩
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (P : Set A) from LinearPowers.dense F) ε hε
  obtain ⟨m,c,x,n,hx,eq⟩ := expand g hg
  refine ⟨m,c,x,n,hx,?_⟩
  intro y hy
  let z : K := ⟨y,by simpa [K,Metric.mem_sphere] using hy⟩
  have h (w : K) : |f w - g w| ≤ ε := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := F) (g := g) w).trans hfg.le
  have h₁ : |f y - g z| ≤ ε := h z
  have h₂ : |f (-y) - g (antipode z)| ≤ ε := h (antipode z)
  rw [he] at h₂
  change |f y - ∑ i, c i * Haar.height ℝ (x i) z ^ (n i)| ≤ ε
  rw [← eq z]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end ProjectiveMomentLifting.JointBound
