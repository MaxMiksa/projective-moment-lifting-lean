import ProjectiveMomentLifting.CouplingSeparation

namespace ProjectiveMomentLifting.Coupling
open Set
variable {X V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The space of readings is closed in the product topology. Compactness
is used on the box of admissible readings, not on the coefficients. -/
theorem global_fit (T : V →ₗ[ℝ] (X → ℝ)) (g : X → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (ι : Type) [Fintype ι] (x : ι → X) (c : ι → ℝ),
      (∀ v, ∑ i, c i * T v (x i) = 0) → |∑ i, c i * g (x i)| ≤ C * ∑ i, |c i|) :
    ∃ v, ∀ i, |g i - T v i| ≤ C := by
  classical
  let box := Set.univ.pi (fun i => Icc (g i-C) (g i+C))
  have hk : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  let R (s : Finset X) : V →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v i => T v i.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let D (s : Finset X) := (fun z : X → ℝ => fun i : s => z i.val) ⁻¹'
    (↑(LinearMap.range (R s)) : Set (s → ℝ))
  have closed (s) : IsClosed (D s) := by
    haveI := (R s).finiteDimensional_range
    exact (LinearMap.range (R s)).closed_of_finiteDimensional.preimage
      (continuous_pi fun i => continuous_apply i.val)
  have finite (u : Finset (Finset X)) : (box ∩ ⋂ s ∈ u, D s).Nonempty := by
    let t := u.biUnion id
    obtain ⟨v,hv⟩ := finite_fit (R t) (fun i => g i.val) hC (h t Subtype.val)
    let z := fun i => if i ∈ t then T v i else g i
    refine ⟨z,?_,mem_iInter₂.mpr ?_⟩
    · intro i _
      by_cases hi : i ∈ t
      · have he : |g i - T v i| ≤ C := hv ⟨i,hi⟩
        rw [abs_le] at he
        simp only [z,if_pos hi,mem_Icc]
        constructor <;> linarith
      simp [z,hi,hC]
    · intro s hs
      refine ⟨v,?_⟩
      funext i
      have hi : i.val ∈ t := Finset.mem_biUnion.mpr ⟨s,hs,i.property⟩
      exact (if_pos hi).symm
  obtain ⟨z,hz,hD⟩ := hk.inter_iInter_nonempty D closed finite
  haveI := T.finiteDimensional_range
  have mem : z ∈ closure (↑(LinearMap.range T) : Set (X → ℝ)) := by
    rw [mem_closure_iff]
    intro o ho zo
    obtain ⟨s,U,hU,sub⟩ := isOpen_pi_iff.mp ho z zo
    obtain ⟨v,eq⟩ := mem_iInter.mp hD s
    refine ⟨T v,sub ?_,v,rfl⟩
    intro i hi
    have e : T v i = z i := congrFun eq ⟨i,hi⟩
    rw [e]
    exact (hU i hi).2
  rw [(LinearMap.range T).closed_of_finiteDimensional.closure_eq] at mem
  obtain ⟨v,rfl⟩ := mem
  refine ⟨v,fun i => ?_⟩
  have e := hz i (mem_univ i)
  exact abs_le.mpr ⟨by linarith [e.2],by linarith [e.1]⟩

end ProjectiveMomentLifting.Coupling
