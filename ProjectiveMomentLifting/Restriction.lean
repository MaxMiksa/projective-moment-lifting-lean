import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

noncomputable section
namespace ProjectiveMomentLifting.Restriction

open scoped InnerProductSpace
open Submodule
universe u

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] {f : H → ℝ} {ε : ℝ}

/-- The total mass exists as an unordered sum on every complete orthonormal family. -/
def BasisMass (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    (f : H → ℝ) (ε : ℝ) : Prop :=
  ∀ (ι : Type u) (b : ι → H), Orthonormal 𝕜 b →
    (span 𝕜 (Set.range b))ᗮ = ⊥ →
    ∃ a : ℝ, HasSum (fun i => f (b i)) a ∧ |a - 1| ≤ ε

lemma complete_iff {ι : Type*} (b : ι → H) :
    (span 𝕜 (Set.range b))ᗮ = ⊥ ↔
      ∀ x : H, (∀ i, ⟪b i, x⟫_𝕜 = 0) → x = 0 := by
  constructor
  · intro h x hx
    rw [← Submodule.mem_bot 𝕜, ← h, mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hx i
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]
  · intro h
    apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot 𝕜).mpr (h x fun i =>
      (mem_orthogonal _ _).mp hx _ (subset_span (Set.mem_range_self i)))

lemma complete_iff_dense [CompleteSpace H] {ι : Type*} (b : ι → H) :
    (span 𝕜 (Set.range b))ᗮ = ⊥ ↔ Dense (span 𝕜 (Set.range b) : Set H) := by
  constructor
  · intro h x
    rw [← Submodule.topologicalClosure_coe, ← orthogonal_orthogonal_eq_closure, h,
      bot_orthogonal_eq_top]
    trivial
  · intro h
    apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot 𝕜).mpr (h.eq_zero_of_mem_orthogonal hx)

/-- Reindex by the range to allow index types in arbitrary universes. -/
lemma BasisMass.apply {ι : Type*} (h : BasisMass 𝕜 f ε) {b : ι → H}
    (hb : Orthonormal 𝕜 b) (hc : (span 𝕜 (Set.range b))ᗮ = ⊥) :
    ∃ a : ℝ, HasSum (fun i => f (b i)) a ∧ |a - 1| ≤ ε := by
  let e := Equiv.ofInjective b hb.linearIndependent.injective
  have he := hb.comp e.symm e.symm.injective
  have hr : Set.range (b ∘ e.symm) = Set.range b :=
    Function.Surjective.range_comp e.symm.surjective b
  obtain ⟨a, ha, hd⟩ := h _ _ he (by rw [hr]; exact hc)
  refine ⟨a, ?_, hd⟩
  simpa [Function.comp_def] using (e.hasSum_iff.mpr ha)

lemma BasisMass.hasSum_one {ι : Type*} (h : BasisMass 𝕜 f ε) (hz : ε = 0)
    {b : ι → H} (hb : Orthonormal 𝕜 b) (hc : (span 𝕜 (Set.range b))ᗮ = ⊥) :
    HasSum (fun i => f (b i)) 1 := by
  obtain ⟨a, ha, hd⟩ := h.apply hb hc
  rw [hz] at hd
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hd)) ▸ ha

/-- Existence does not require a countable index set. -/
theorem exists_complete (𝕜 : Type*) [RCLike 𝕜] (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :
    ∃ (ι : Type u) (b : ι → E), Orthonormal 𝕜 b ∧ (span 𝕜 (Set.range b))ᗮ = ⊥ := by
  obtain ⟨s, -, hs, hm⟩ := exists_maximal_orthonormal (orthonormal_empty 𝕜 E)
  refine ⟨s, Subtype.val, hs, ?_⟩
  rw [Subtype.range_coe]
  exact (maximal_orthonormal_iff_orthogonalComplement_eq_bot hs).mp hm

lemma BasisMass.exists_hasSum_one (h : BasisMass 𝕜 f ε) (hz : ε = 0) :
    ∃ (ι : Type u) (b : ι → H), Orthonormal 𝕜 b ∧
      (span 𝕜 (Set.range b))ᗮ = ⊥ ∧ HasSum (fun i => f (b i)) 1 := by
  obtain ⟨ι, b, hb, hc⟩ := exists_complete 𝕜 H
  exact ⟨ι, b, hb, hc, h.hasSum_one hz hb hc⟩

variable {V : Submodule 𝕜 H} {ι : Type*}

def join {n : ℕ} (w : Fin n → V) (b : ι → Vᗮ) : Fin n ⊕ ι → H :=
  Sum.elim (fun i => (w i : H)) (fun j => (b j : H))

lemma join_orthonormal {n : ℕ} {w : Fin n → V} {b : ι → Vᗮ}
    (hw : Orthonormal 𝕜 w) (hb : Orthonormal 𝕜 b) :
    Orthonormal 𝕜 (join w b) := by
  constructor
  · rintro (i | j)
    · exact hw.1 i
    · exact hb.1 j
  · rintro (i | j) (k | l) h
    · exact hw.2 (fun he => h (congrArg Sum.inl he))
    · exact (V.mem_orthogonal _).mp (b l).property _ (w i).property
    · exact inner_eq_zero_symm.mp ((V.mem_orthogonal _).mp (b j).property _ (w k).property)
    · exact hb.2 (fun he => h (congrArg Sum.inr he))

lemma join_complete [FiniteDimensional 𝕜 V]
    {w : Fin (Module.finrank 𝕜 V) → V} {b : ι → Vᗮ}
    (hw : Orthonormal 𝕜 w) (hc : (span 𝕜 (Set.range b))ᗮ = ⊥) :
    (span 𝕜 (Set.range (join w b)))ᗮ = ⊥ := by
  apply (complete_iff _).mpr
  intro x hx
  have hV : x ∈ Vᗮ := by
    rw [mem_orthogonal]
    intro y hy
    have htop := hw.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
    have hmem : (⟨y, hy⟩ : V) ∈ span 𝕜 (Set.range w) := by rw [htop]; trivial
    change ⟪((⟨y, hy⟩ : V) : H), x⟫_𝕜 = 0
    exact Submodule.span_induction (R := 𝕜) (s := Set.range w)
      (p := fun (z : V) _ => ⟪(z : H), x⟫_𝕜 = 0)
      (fun z hz => by obtain ⟨i, rfl⟩ := hz; exact hx (.inl i))
      (inner_zero_left _)
      (fun a d _ _ ha hd => by
        change ⟪(a : H) + (d : H), x⟫_𝕜 = 0
        rw [inner_add_left, ha, hd, add_zero])
      (fun r a _ ha => by
        change ⟪r • (a : H), x⟫_𝕜 = 0
        rw [inner_smul_left, ha, mul_zero])
      hmem
  have hzero := (complete_iff b).mp hc ⟨x, hV⟩ (fun j => hx (.inr j))
  exact congrArg (fun z : Vᗮ => (z : H)) hzero

/-- No change of the complementary family is needed when the finite frame varies. -/
lemma BasisMass.split [FiniteDimensional 𝕜 V] (h : BasisMass 𝕜 f ε)
    {b : ι → Vᗮ} (hb : Orthonormal 𝕜 b) (hc : (span 𝕜 (Set.range b))ᗮ = ⊥)
    {w : Fin (Module.finrank 𝕜 V) → V} (hw : Orthonormal 𝕜 w) :
    HasSum (fun j => f (b j)) (∑' j, f (b j)) ∧
      |(∑ i, f (w i)) - (1 - ∑' j, f (b j))| ≤ ε := by
  obtain ⟨a, ha, hd⟩ := h.apply (join_orthonormal hw hb) (join_complete hw hc)
  have ht : Summable (fun j => f (b j)) :=
    ha.summable.comp_injective Sum.inr_injective
  have he : HasSum (fun i => f (join w b i)) ((∑ i, f (w i)) + ∑' j, f (b j)) :=
    HasSum.sum (hasSum_fintype (fun i => f (w i))) ht.hasSum
  refine ⟨ht.hasSum, ?_⟩
  have eq : (∑ i, f (w i)) - (1 - ∑' j, f (b j)) = a - 1 := by
    linarith [he.unique ha]
  rwa [eq]

/-- A single center works for every ordered orthonormal basis of V. -/
theorem BasisMass.frames (h : BasisMass 𝕜 f ε)
    (hf : ∀ x : H, ‖x‖ = 1 → 0 ≤ f x) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] :
    ∃ c : ℝ, c ≤ 1 ∧ ∀ w : Fin (Module.finrank 𝕜 V) → V, Orthonormal 𝕜 w →
      |(∑ i, f (w i)) - c| ≤ ε := by
  obtain ⟨ι, b, hb, hc⟩ := exists_complete 𝕜 Vᗮ
  refine ⟨1 - ∑' j, f (b j), sub_le_self _ ?_, fun _ hw => (h.split hb hc hw).2⟩
  exact tsum_nonneg fun j => hf _ (hb.1 j)

end ProjectiveMomentLifting.Restriction
