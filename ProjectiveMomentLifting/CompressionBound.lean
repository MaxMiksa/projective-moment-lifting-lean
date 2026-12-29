import ProjectiveMomentLifting.SamplingMatrix
import ProjectiveMomentLifting.TraceFit

/-! Normalization of basis tests and transport of fits to the quotient. -/
noncomputable section
namespace ProjectiveMomentLifting.Sampling
open Quotient Finite Rates
open scoped ComplexConjugate InnerProductSpace

variable {K : Type} [RCLike K] {d N : ℕ}

def residual (f : Vec K d → ℝ) (A : Square K d) (r : ℝ) (x : Space K d) : ℝ :=
  (f x - Q A x) / r

theorem residual_measurable {f : Vec K d → ℝ} (hf : BorelRay f) (A : Square K d) (r : ℝ) :
    @Measurable _ _ (borel _) _ (residual f A r) := by
  letI := borel (Space K d)
  letI : BorelSpace (Space K d) := ⟨rfl⟩
  letI := borel (Vec K d)
  letI : BorelSpace (Vec K d) := ⟨rfl⟩
  have hc : Continuous (fun x : Space K d => (x : Vec K d)) :=
    continuous_pi fun i => (EuclideanSpace.proj i).continuous
  have hq : Continuous (Q A) := by
    unfold Q
    apply RCLike.continuous_re.comp
    apply continuous_finset_sum
    intro i _
    exact (continuous_star.comp (continuous_apply i)).mul (by fun_prop)
  exact ((hf.1.comp hc.measurable).sub (hq.comp hc).measurable).div_const r

theorem basis_sum (A U : Square K d) (hu : Quotient.Basis U) :
    ∑ i, Q A (U i) = RCLike.re (∑ j, A j j) := by
  unfold Q
  rw [← map_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e (k : Fin d) : (∑ i, conj (U i j) * (A j k * U i k)) =
      A j k * (if k = j then 1 else 0) := by
    rw [← hu.1 k j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp [e]

theorem basis_of_orthonormal {u : Fin d → Space K d} (hu : Orthonormal K u) :
    Quotient.Basis (fun i => (u i : Vec K d)) := by
  have h := OrbitLaw.coord_basis (EuclideanSpace.basisFun (Fin d) K)
    finrank_euclideanSpace_fin hu
  have e (i : Fin d) : OrbitLaw.coords (EuclideanSpace.basisFun (Fin d) K) (u i) =
      (u i : Vec K d) := by
    funext j
    simp [OrbitLaw.coords,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  simp_rw [e] at h
  exact h

theorem residual_frames {f : Vec K d → ℝ} {r : ℝ} (hr : 0 < r) (h : r ∈ Radii f)
    (A : Square K d) :
    ∃ c : ℝ, Positive.Frames K (Fin d) (residual f A r) c 1 := by
  obtain ⟨m,hm⟩ := h
  refine ⟨(m - RCLike.re (∑ j, A j j))/r,?_⟩
  intro u hu
  have hb := basis_of_orthonormal hu
  unfold residual
  rw [← Finset.sum_div,Finset.sum_sub_distrib,basis_sum _ _ hb,← sub_div,
    sub_sub_sub_cancel_right,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
  exact hm _ hb

/-- Uniform trace control of the residual of a single quadratic form. -/
def Centering (K : Type) [RCLike K] (d N : ℕ) : Prop :=
  ∀ f : Vec K d → ℝ, BorelRay f → ∀ r : ℝ, 0 < r → r ∈ Radii f →
    ∃ A : Square K d, Hermitian A ∧
      (∀ x, ‖x‖ = 1 → |residual f A r x| ≤ 4) ∧
      LocalFit.SmallTrace K (residual f A r) (rankCap N)

abbrev Point (K : Type) [RCLike K] (d : ℕ) := {x : Vec K d // UnitVec x}
def liftPoint (x : Point K d) := vector x.val

local instance : InnerProductSpace ℝ (Feature K d) :=
  InnerProductSpace.rclikeToReal K _

theorem error_of_fit {f : Vec K d → ℝ} {A : Square K d} (ha : Hermitian A)
    {r : ℝ} (hr : 0 < r) {a : ℝ} (hn : 0 < N)
    (fit : Empirical.Fits (feature ∘ liftPoint) (residual f A r ∘ liftPoint) N a) :
    (a + empirical N)*r ∈ Errors f := by
  obtain ⟨w,hw⟩ := global_fit (fun x => feature_unit (vector_unit x.property)) hn fit
  obtain ⟨B,hB,eB⟩ := hermitian_part (fun i j => w (i,j))
  refine ⟨A + affine B r 0,hermitian_add ha (hermitian_affine hB _ _),?_⟩
  intro x hx
  have h := hw ⟨x,hx⟩
  simp only [Function.comp_apply,feature_eval] at h
  change |(f x - Q A x)/r - Q (fun i j => w (i,j)) x| ≤ _ at h
  rw [← eB x hx] at h
  rw [Q_add,eval_affine _ _ _ hx,show f x - (Q A x + (r * Q B x + 0)) =
    ((f x - Q A x)/r - Q B x)*r by field_simp; ring,abs_mul,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_right h hr.le

theorem quotient_bound (hn : admissible d N)
    (fit : ∀ f : Vec K d → ℝ, BorelRay f → ∀ r : ℝ, 0 < r → r ∈ Radii f →
      (2 + slack d N + empirical N)*r ∈ Errors f) :
    Cquot K d ≤ 2 + slack d N + empirical N := by
  have hd : 3 ≤ d := by
    have h₁ := hn.1
    have h₂ := hn.2.1
    unfold rankCap at h₂
    omega
  have hu : 0 < 2 + slack d N + empirical N := by unfold slack empirical; positivity
  apply csSup_le ⟨_,witness_ratio K hd⟩
  rintro _ ⟨f,hf,hr,rfl⟩
  rw [div_le_iff₀ hr,mul_comm,← div_le_iff₀ hu]
  have hne : (Radii f).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,Real.sInf_empty] at hr
    exact lt_irrefl _ hr
  have hrad : BddBelow (Radii f) := by
    refine ⟨0,?_⟩
    rintro r ⟨m,hm⟩
    let b : Fin d := ⟨0,by omega⟩
    let c : Fin d := ⟨1,by omega⟩
    have hbc : b ≠ c := by simp [b,c]
    exact (abs_nonneg _).trans (hm _ (rotate_basis K hbc))
  apply le_csInf hne
  intro r h
  rw [div_le_iff₀ hu,mul_comm]
  refine csInf_le ⟨0,?_⟩ (fit f hf r (hr.trans_le (csInf_le hrad h)) h)
  rintro R ⟨A,_,hR⟩
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  exact (abs_nonneg _).trans (hR _ (plane_unit hij (x := 1) (y := 0) (by norm_num)))

end ProjectiveMomentLifting.Sampling
