import ProjectiveMomentLifting.LocalFitOrbit

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open MeasureTheory SharpDensity Positive Density Rates Module Real
open scoped InnerProductSpace Classical
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [FiniteDimensional 𝕜 E] [CompleteSpace E]

/-- Apply finite separation on the whole local space. -/
lemma support_finite {g : E → ℝ} {U : ℝ}
    (hg : ∀ x, ‖x‖ = 1 → 0 ≤ g x) (hb : budget 𝕜 g U) (hU : 0 < U)
    [Fintype ι] (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ T : E →L[𝕜] E, T.IsPositive ∧ TraceLE T U ∧ ∀ i, g (x i) ≤ q T (x i) := by
  let W := (⊤ : Submodule 𝕜 E)
  let y := fun i => (⟨x i,Submodule.mem_top⟩ : W)
  have he : budget 𝕜 (fun v : W => g v) U := by
    intro κ _ v p hv hp hr
    exact hb _ (fun i => (v i : E)) p hv hp (fun z => hr (⟨z,Submodule.mem_top⟩ : W))
  exact SharpDensity.support W (fun z hz => hg z hz) he hU y hx

/-- Compactness of simultaneous readings extends finite domination to
every unit vector, so the eigenbasis can be chosen after separation. -/
lemma support_all {g : E → ℝ} {U : ℝ}
    (hg : ∀ x, ‖x‖ = 1 → 0 ≤ g x) (hb : budget 𝕜 g U) (hU : 0 < U) :
    ∃ T : E →L[𝕜] E, T.IsPositive ∧ TraceLE T U ∧ ∀ x, ‖x‖ = 1 → g x ≤ q T x := by
  let X := {x : E // ‖x‖ = 1}
  let s := fun x : X => {y : X → ℝ | g x ≤ y x}
  have hc (x : X) : IsClosed (s x) := isClosed_le continuous_const (continuous_apply x)
  have hf (u : Finset X) : (readings 𝕜 (fun x : X => x.val) U ∩ ⋂ x ∈ u, s x).Nonempty := by
    obtain ⟨T,hT,ht,he⟩ := support_finite hg hb hU (fun i : u => i.val.val)
      (fun i => i.val.property)
    exact ⟨fun x => q T x, ⟨T,hT,ht,fun _ => rfl⟩,
      Set.mem_iInter₂.mpr fun x hx => he ⟨x,hx⟩⟩
  obtain ⟨y,⟨T,hT,ht,he⟩,hy⟩ :=
    (compact_readings (𝕜 := 𝕜) (fun x : X => x.val) hU.le).inter_iInter_nonempty s hc hf
  exact ⟨T,hT,ht, fun x hx => (show g x ≤ y ⟨x,hx⟩ from
    Set.mem_iInter.mp hy ⟨x,hx⟩).trans_eq (he ⟨x,hx⟩).symm⟩

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] in
/-- Keep precisely the columns in the chosen subset unsplit. -/
lemma mixed {F : E → ℝ} {c : ℝ} {d n : ℕ} (hl : restricted 𝕜 F c d)
    (hn : 0 < n) (hs : n * finrank 𝕜 E ≤ d)
    (u : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (s : Finset (Fin (finrank 𝕜 E))) :
    |(∑ i ∈ s, F (u i)) + (∑ i ∈ sᶜ, charge 𝕜 F (u i) n) - c| ≤ 1 := by
  let r := fun i => if i ∈ s then 1 else n
  have hr (i) : 0 < r i := by unfold r; split <;> omega
  let w := fun a : (Σ i, Fin (r i)) => piece 𝕜 (u a.1) (1 / (r a.1 : ℝ))
  have hw : ParsevalList 𝕜 w := by
    intro y
    rw [Fintype.sum_sigma, ← u.sum_sq_norm_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (r i : ℝ) ≠ 0 := by exact_mod_cast (hr i).ne'
    simp only [w, piece_sq _ _ (by positivity : 0 ≤ 1 / (r i : ℝ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hc : Fintype.card (Σ i, Fin (r i)) ≤ d := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h : ∑ i, r i ≤ ∑ _ : Fin (finrank 𝕜 E), n :=
      Finset.sum_le_sum fun i _ => by unfold r; split <;> omega
    simpa [mul_comm] using h.trans (by simpa [mul_comm] using hs : (∑ _ : Fin (finrank 𝕜 E), n) ≤ d)
  have h := hl _ w hw hc
  rw [Fintype.sum_sigma] at h
  have he : |(∑ i, charge 𝕜 F (u i) (r i)) - c| ≤ 1 := by simpa [charge,w] using h
  rw [← Finset.sum_add_sum_compl s] at he
  convert he using 4
  · apply Finset.sum_congr rfl
    intro i hi
    simp [charge,r,hi,piece]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [r,Finset.mem_compl.mp hi]

end ProjectiveMomentLifting.LocalFit
