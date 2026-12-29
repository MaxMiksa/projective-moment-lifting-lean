import Mathlib.Analysis.Normed.Group.Quotient
import ProjectiveMomentLifting.Grouped

noncomputable section
namespace ProjectiveMomentLifting.Duality
open Grouped
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : Submodule ℝ F}

theorem distance_eq (Q : Submodule ℝ F) (f : F) :
    Split.distance Q f = ‖Q.mkQ f‖ := by
  change _ = ‖(f : F ⧸ Q.toAddSubgroup)‖
  rw [QuotientAddGroup.norm_mk, Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]
  rfl

theorem separation (hQ : IsClosed (Q : Set F)) (f : F) :
    ∃ σ : annihilator Q, ‖σ.val‖ ≤ 1 ∧ σ.val f = Split.distance Q f := by
  letI := hQ
  rw [distance_eq]
  by_cases h : Q.mkQ f = 0
  · refine ⟨0, ?_, ?_⟩ <;> simp [h]
  obtain ⟨g,hg,he⟩ := exists_dual_vector ℝ _ h
  let R := Q.mkQ.mkContinuous 1 (fun x => by
    rw [one_mul]; exact Submodule.Quotient.norm_mk_le Q x)
  refine ⟨⟨g.comp R, ?_⟩, ?_, he⟩
  · intro q hq
    change g (Q.mkQ q) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hq, map_zero]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    refine (g.le_opNorm (R x)).trans ?_
    rw [hg,one_mul,one_mul]
    exact Submodule.Quotient.norm_mk_le Q x

theorem dominates (σ : annihilator Q) (hs : ‖σ.val‖ ≤ 1) (f : F) :
    |σ.val f| ≤ Split.distance Q f := by
  apply le_ciInf
  intro q
  have h := σ.val.le_opNorm (f-q.val)
  rw [map_sub, σ.property _ q.property, sub_zero, Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hs)

theorem dual_distance (hQ : IsClosed (Q : Set F)) (f : F) :
    IsGreatest {r : ℝ | ∃ σ : annihilator Q, ‖σ.val‖ ≤ 1 ∧ |σ.val f| = r}
      (Split.distance Q f) := by
  obtain ⟨σ,hσ,he⟩ := separation hQ f
  constructor
  · refine ⟨σ,hσ,?_⟩
    rw [he, distance_eq, abs_of_nonneg (norm_nonneg _)]
  · rintro _ ⟨τ,hτ,rfl⟩
    exact dominates τ hτ f

variable {S : F →ₗ[ℝ] G} {u : G} {U V : ℝ}

def supports (S : F →ₗ[ℝ] G) (u : G) (σ : F →L[ℝ] ℝ) (C : ℝ) :=
  ∃ L : G →L[ℝ] ℝ, L u = 0 ∧ (∀ f, L (S f) = σ f) ∧ ‖L‖ ≤ C

theorem minimum (k : Split Q u S U V) (hu : u ∈ LinearMap.range S)
    (σ : annihilator Q) :
    ∃ L : G →L[ℝ] ℝ, L u = 0 ∧ (∀ f, L (S f) = σ.val f) ∧
      ∀ C, supports S u σ.val C ↔ ‖L‖ ≤ C := by
  let p := LinearMap.range S
  let g := (k.lift σ).comp p.subtypeL
  obtain ⟨L,hL,hn⟩ := Real.exists_extension_norm_eq p g
  have h : L u = 0 := (hL ⟨u,hu⟩).trans (k.zero_mass σ)
  have e (f) : L (S f) = σ.val f := (hL ⟨S f,f,rfl⟩).trans (k.right_inverse σ f)
  refine ⟨L,h,e,fun C => ⟨?_, fun hC => ⟨L,h,e,hC⟩⟩⟩
  rintro ⟨M,_,hM,hC⟩
  rw [hn]
  apply le_trans _ hC
  apply g.opNorm_le_bound (norm_nonneg M)
  rintro ⟨y,f,rfl⟩
  change ‖k.lift σ (S f)‖ ≤ ‖M‖ * ‖S f‖
  rw [k.right_inverse, ← hM]
  exact M.le_opNorm _

theorem quotient_duality (k : Split Q u S U V) (hQ : IsClosed (Q : Set F))
    (hu : u ∈ LinearMap.range S) {C : ℝ} (hc : 0 ≤ C) :
    (∀ f, Split.distance Q f ≤ C * Split.defect u (S f)) ↔
    ∀ σ : annihilator Q, ‖σ.val‖ ≤ 1 → supports S u σ.val C := by
  constructor
  · intro h σ hσ
    let p := LinearMap.range S
    let g := (k.lift σ).comp p.subtypeL
    obtain ⟨L,hL,hn⟩ := Real.exists_extension_norm_eq p g
    refine ⟨L, (hL ⟨u,hu⟩).trans (k.zero_mass σ),
      fun f => (hL ⟨S f,f,rfl⟩).trans (k.right_inverse σ f), ?_⟩
    rw [hn]
    apply g.opNorm_le_bound hc
    rintro ⟨y,f,rfl⟩
    change ‖k.lift σ (S f)‖ ≤ C * ‖S f‖
    rw [k.right_inverse, Real.norm_eq_abs]
    refine ((dominates σ hσ f).trans (h f)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have he : Split.defect u (S f) ≤ ‖S f - (0:ℝ) • u‖ :=
      ciInf_le (f := fun b : ℝ => ‖S f - b • u‖)
        ⟨0,by rintro _ ⟨b,rfl⟩; exact norm_nonneg _⟩ 0
    simpa using he
  · intro h f
    obtain ⟨σ,hσ,he⟩ := separation hQ f
    obtain ⟨L,hl,hL,hn⟩ := h σ hσ
    have bound (b : ℝ) : Split.distance Q f ≤ C * ‖S f - b • u‖ := by
      have ht := L.le_opNorm (S f - b • u)
      rw [map_sub,map_smul,hl,smul_zero,sub_zero,hL,he,Real.norm_eq_abs] at ht
      exact ((le_abs_self _).trans ht).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    rcases hc.eq_or_lt with h0 | h0
    · simpa [← h0] using bound 0
    rw [mul_comm, ← div_le_iff₀ h0]
    apply le_ciInf
    intro b
    rw [div_le_iff₀ h0,mul_comm]
    exact bound b

end ProjectiveMomentLifting.Duality
