import ProjectiveMomentLifting.BlockPacking

noncomputable section
namespace ProjectiveMomentLifting.Block
open Module ContinuousLinearMap
open scoped InnerProductSpace Classical
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {H W : Submodule 𝕜 E} {F : E → ℝ}

/-- Width is a supremum of differences, not an assumed maximum. -/
def width (F : E → ℝ) (W : Submodule 𝕜 E) : ℝ :=
  sSup {r | ∃ b c : OrthonormalBasis (Fin 3) 𝕜 W,
    r = (∑ i, F (b i : E)) - ∑ i, F (c i : E)}

def OrthogonalTriples (H : Submodule 𝕜 E) (S : Finset (Submodule 𝕜 E)) : Prop :=
  (∀ W ∈ S, W ≤ H ∧ finrank 𝕜 W = 3) ∧
  ∀ V ∈ S, ∀ W ∈ S, V ≠ W → V ≤ Wᗮ

variable (𝕜) in
def totals (F : E → ℝ) : Set ℝ :=
  {a | ∃ S : Finset (Submodule 𝕜 E), OrthogonalTriples ⊤ S ∧ a = ∑ W ∈ S, width F W}

private lemma gap_le_width (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    (d : finrank 𝕜 W = 3) (b c : OrthonormalBasis (Fin 3) 𝕜 W) :
    (∑ i, F (b i : E)) - (∑ i, F (c i : E)) ≤ width F W := by
  refine le_csSup ⟨2 * delta 𝕜 F,?_⟩ ⟨b,c,rfl⟩
  rintro _ ⟨u,v,rfl⟩
  simpa only [add_zero] using packing_le_oscillation hb (.insert le_top d u v (.empty _))

private lemma insert_family {S : Finset (Submodule 𝕜 E)}
    (hw : W ≤ H) (d : finrank 𝕜 W = 3) (ht : OrthogonalTriples (H ⊓ Wᗮ) S) :
    W ∉ S ∧ OrthogonalTriples H (insert W S) := by
  constructor
  · intro h
    have hw' : W ≤ Wᗮ := (ht.1 W h).1.trans inf_le_right
    have he := split_rank (le_refl W) d
    rw [inf_eq_left.mpr hw'] at he
    omega
  constructor
  · intro V hV
    rcases Finset.mem_insert.mp hV with rfl|hv
    · exact ⟨hw,d⟩
    · exact ⟨(ht.1 V hv).1.trans inf_le_left,(ht.1 V hv).2⟩
  · intro V hV U hU hn
    rcases Finset.mem_insert.mp hV with rfl|hv <;>
      rcases Finset.mem_insert.mp hU with rfl|hu
    · exact (hn rfl).elim
    · intro x hx
      apply (U.mem_orthogonal' x).mpr
      intro y hy
      exact (V.mem_orthogonal y).mp ((ht.1 U hu).1 hy).2 x hx
    · exact (ht.1 V hv).1.trans inf_le_right
    · exact ht.2 V hv U hu hn

private lemma dominate (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    {a : ℝ} (hp : Packing F H a) :
    ∃ S, OrthogonalTriples H S ∧ a ≤ ∑ W ∈ S, width F W := by
  induction hp with
  | empty H => exact ⟨∅,by simp [OrthogonalTriples]⟩
  | @insert H W s h d b c _ ih =>
    obtain ⟨S,hS,hs⟩ := ih
    obtain ⟨hn,hf⟩ := insert_family h d hS
    refine ⟨insert W S,hf,?_⟩
    rw [Finset.sum_insert hn]
    exact add_le_add (gap_le_width hb d b c) hs

/-- Supremizing one block at a time works for all finite families,
without compactness of the graph of the datum. -/
lemma sum_width_le {S : Finset (Submodule 𝕜 E)} (hs : OrthogonalTriples H S)
    {A : ℝ} (ha : ∀ a, Packing F H a → a ≤ A) : ∑ W ∈ S, width F W ≤ A := by
  induction S using Finset.induction_on generalizing H A with
  | empty =>
    rw [Finset.sum_empty]
    exact ha _ (.empty H)
  | @insert W S hn ih =>
    have hw := Finset.mem_insert_self W S
    obtain ⟨hle,d⟩ := hs.1 W hw
    have ht : OrthogonalTriples (H ⊓ Wᗮ) S := by
      constructor
      · intro V hv
        have hV : V ∈ insert W S := Finset.mem_insert_of_mem hv
        exact ⟨le_inf (hs.1 V hV).1
          (hs.2 V hV W hw (by rintro rfl; contradiction)),(hs.1 V hV).2⟩
      · intro V hv U hu
        exact hs.2 V (Finset.mem_insert_of_mem hv) U (Finset.mem_insert_of_mem hu)
    rw [Finset.sum_insert hn,← le_sub_iff_add_le]
    let b := (stdOrthonormalBasis 𝕜 W).reindex (finCongr d)
    refine csSup_le ⟨_,b,b,rfl⟩ ?_
    rintro _ ⟨u,v,rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih ht
    intro a hp
    rw [le_sub_iff_add_le']
    exact ha _ (.insert hle d u v hp)

variable (𝕜) in
/-- The recursive budget equals the supremum of the sums of the actual
oscillations on arbitrary finite pairwise orthogonal three-dimensional subspaces. -/
theorem packingThree_eq (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C) :
    packingThree 𝕜 F ⊤ = sSup (totals 𝕜 F) := by
  have hu : ∀ a ∈ totals 𝕜 F, a ≤ packingThree 𝕜 F ⊤ := by
    rintro _ ⟨S,hS,rfl⟩
    exact sum_width_le hS (fun _ hp => packing_le_packingThree hb hp)
  apply le_antisymm
  · refine csSup_le ⟨0,Packing.empty _⟩ ?_
    intro a hp
    obtain ⟨S,hS,ha⟩ := dominate hb hp
    exact ha.trans (le_csSup ⟨_,hu⟩ ⟨S,hS,rfl⟩)
  · exact csSup_le ⟨0,∅,by simp [OrthogonalTriples]⟩ hu

end ProjectiveMomentLifting.Block
