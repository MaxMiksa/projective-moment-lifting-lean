import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

noncomputable section
namespace ProjectiveMomentLifting.Block
open Module
open scoped InnerProductSpace Classical
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {H W : Submodule 𝕜 E} {F : E → ℝ}

/-- A packing records two independent choices of basis on each block.
The residual space is intersected with the orthogonal complement at every step. -/
inductive Packing (F : E → ℝ) : Submodule 𝕜 E → ℝ → Prop
  | empty (H : Submodule 𝕜 E) : Packing F H 0
  | insert {H W : Submodule 𝕜 E} {s : ℝ}
      (h : W ≤ H) (d : finrank 𝕜 W = 3)
      (b c : OrthonormalBasis (Fin 3) 𝕜 W)
      (tail : Packing F (H ⊓ Wᗮ) s) :
      Packing F H (((∑ i, F (b i : E)) - ∑ i, F (c i : E)) + s)

variable (𝕜) in
def packingThree (F : E → ℝ) (H : Submodule 𝕜 E) : ℝ :=
  sSup {s | Packing F H s}

variable (𝕜) in
def basisSums (F : E → ℝ) : Set ℝ :=
  Set.range fun b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E => ∑ i, F (b i)

variable (𝕜) in
def delta (F : E → ℝ) : ℝ := (sSup (basisSums 𝕜 F) - sInf (basisSums 𝕜 F)) / 2

private def FrameSum (F : E → ℝ) (H : Submodule 𝕜 E) (s : ℝ) : Prop :=
  ∃ v : Fin (finrank 𝕜 H) → E, Orthonormal 𝕜 v ∧ (∀ i, v i ∈ H) ∧ ∑ i, F (v i) = s

private lemma ambient {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 W) :
    Orthonormal 𝕜 (fun i => (b i : E)) := by
  rw [orthonormal_iff_ite]
  intro i j
  exact orthonormal_iff_ite.mp b.orthonormal i j

lemma split_rank (h : W ≤ H) (d : finrank 𝕜 W = 3) :
    3 + finrank 𝕜 (H ⊓ Wᗮ : Submodule 𝕜 E) = finrank 𝕜 H := by
  rw [inf_comm, ← d]
  exact Submodule.finrank_add_inf_finrank_orthogonal h

private lemma prepend {s : ℝ} (h : W ≤ H) (d : finrank 𝕜 W = 3)
    (b : OrthonormalBasis (Fin 3) 𝕜 W) (hs : FrameSum F (H ⊓ Wᗮ) s) :
    FrameSum F H ((∑ i, F (b i : E)) + s) := by
  obtain ⟨v,hv,hm,rfl⟩ := hs
  let n := finrank 𝕜 (H ⊓ Wᗮ : Submodule 𝕜 E)
  let u : Fin 3 ⊕ Fin n → E := Sum.elim (fun i => (b i : E)) v
  have hu : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    rintro (i|i) (j|j)
    · simpa [u] using orthonormal_iff_ite.mp (ambient b) i j
    · simpa [u] using (W.mem_orthogonal _).mp (hm j).2 (b i) (b i).property
    · simpa [u] using (W.mem_orthogonal' _).mp (hm i).2 (b j) (b j).property
    · simpa [u] using orthonormal_iff_ite.mp hv i j
  let e : Fin (finrank 𝕜 H) ≃ Fin 3 ⊕ Fin n :=
    (finCongr (split_rank h d).symm).trans finSumFinEquiv.symm
  refine ⟨u ∘ e,hu.comp e e.injective,?_,?_⟩
  · intro i
    change u (e i) ∈ H
    cases e i with
    | inl j => exact h (b j).property
    | inr j => exact (hm j).1
  · exact (Fintype.sum_equiv e _ (fun i => F (u i)) (fun _ => rfl)).trans
      (Fintype.sum_sum_type _)

private lemma realize {s : ℝ} (hp : Packing F H s) :
    ∃ a b, FrameSum F H a ∧ FrameSum F H b ∧ s = a - b := by
  induction hp with
  | empty H =>
    let b := stdOrthonormalBasis 𝕜 H
    have hb : FrameSum F H (∑ i, F (b i : E)) :=
      ⟨_,ambient b,fun i => (b i).property,rfl⟩
    exact ⟨_,_,hb,hb,(sub_self _).symm⟩
  | insert h d b c _ ih =>
    obtain ⟨a,t,ha,ht,he⟩ := ih
    exact ⟨_,_,prepend h d b ha,prepend h d c ht,by rw [he]; ring⟩

private lemma full {s : ℝ} (h : FrameSum F (⊤ : Submodule 𝕜 E) s) :
    s ∈ basisSums 𝕜 F := by
  unfold FrameSum at h
  rw [finrank_top] at h
  obtain ⟨v,hv,_,rfl⟩ := h
  have hh : Orthonormal 𝕜 (Set.univ.restrict v) :=
    hv.comp Subtype.val Subtype.val_injective
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin]) hh
  exact ⟨b,Finset.sum_congr rfl fun i _ => congrArg F (hb i (Set.mem_univ _))⟩

private lemma basis_bound {C : ℝ} (hb : ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    {s : ℝ} (h : s ∈ basisSums 𝕜 F) : |s| ≤ finrank 𝕜 E * C := by
  obtain ⟨b,rfl⟩ := h
  calc
    _ ≤ ∑ i, |F (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (finrank 𝕜 E), C :=
      Finset.sum_le_sum fun i _ => hb _ (b.orthonormal.norm_eq_one i)
    _ = _ := by simp

theorem packing_le_oscillation (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    {s : ℝ} (hp : Packing F (⊤ : Submodule 𝕜 E) s) : s ≤ 2 * delta 𝕜 F := by
  obtain ⟨C,hC⟩ := hb
  have hu : BddAbove (basisSums 𝕜 F) :=
    ⟨_, fun _ h => (abs_le.mp (basis_bound hC h)).2⟩
  have hl : BddBelow (basisSums 𝕜 F) :=
    ⟨_, fun _ h => (abs_le.mp (basis_bound hC h)).1⟩
  obtain ⟨a,b,ha,hb,rfl⟩ := realize hp
  unfold delta
  linarith only [le_csSup hu (full ha),csInf_le hl (full hb)]

variable (𝕜) in
theorem packingThree_le (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C) :
    packingThree 𝕜 F ⊤ ≤ 2 * delta 𝕜 F :=
  csSup_le ⟨0,Packing.empty _⟩ fun _ h => packing_le_oscillation hb h

theorem packing_le_packingThree (hb : ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → |F x| ≤ C)
    {s : ℝ} (hp : Packing F (⊤ : Submodule 𝕜 E) s) : s ≤ packingThree 𝕜 F ⊤ :=
  le_csSup ⟨2 * delta 𝕜 F, fun _ h => packing_le_oscillation hb h⟩ hp

/-- The oscillation of every three-dimensional restriction is bounded by M. -/
def LocalBound (F : E → ℝ) (H : Submodule 𝕜 E) (M : ℝ) : Prop :=
  ∀ W : Submodule 𝕜 E, W ≤ H → finrank 𝕜 W = 3 →
    ∀ b c : OrthonormalBasis (Fin 3) 𝕜 W, (∑ i, F (b i : E)) - (∑ i, F (c i : E)) ≤ M

private def gaps (F : E → ℝ) (H : Submodule 𝕜 E) : Set ℝ :=
  {s | ∃ W : Submodule 𝕜 E, W ≤ H ∧ finrank 𝕜 W = 3 ∧
    ∃ b c : OrthonormalBasis (Fin 3) 𝕜 W, s = (∑ i, F (b i : E)) - ∑ i, F (c i : E)}

private lemma zero_gap (hd : 3 ≤ finrank 𝕜 H) : 0 ∈ gaps F H := by
  let b := stdOrthonormalBasis 𝕜 H
  let v : Fin 3 → E := fun i => b (Fin.castLE hd i)
  have hv : Orthonormal 𝕜 v := (ambient b).comp _ (Fin.castLE_injective hd)
  let V := Submodule.span 𝕜 (Set.range v)
  have hV : V ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (b (Fin.castLE hd i)).property
  have d : finrank 𝕜 V = 3 :=
    (finrank_span_eq_card hv.linearIndependent).trans (Fintype.card_fin _)
  let c := (stdOrthonormalBasis 𝕜 V).reindex (finCongr d)
  exact ⟨V,hV,d,c,c,(sub_self _).symm⟩

/-- Spend the full local supremum, choosing an actual block close enough
to leave a strict reserve for the recursive call, even without attainment. -/
theorem reserve {A B : ℝ} (hd : 3 ≤ finrank 𝕜 H)
    (ha : ∀ s, Packing F H s → s ≤ A) (h : A < B) :
    ∃ (M : ℝ) (W : Submodule 𝕜 E) (R : ℝ), 0 ≤ M ∧ LocalBound F H M ∧
      W ≤ H ∧ finrank 𝕜 W = 3 ∧ (∀ s, Packing F (H ⊓ Wᗮ) s → s ≤ R) ∧ R < B - M := by
  have hu : BddAbove (gaps F H) := by
    refine ⟨A,?_⟩
    rintro _ ⟨V,hV,d,b,c,rfl⟩
    simpa only [add_zero] using ha _ (.insert hV d b c (.empty _))
  have hz : 0 ∈ gaps F H := zero_gap hd
  let M := sSup (gaps F H)
  obtain ⟨s,⟨W,hW,d,b,c,he⟩,hs⟩ := exists_lt_of_lt_csSup
    (show (gaps F H).Nonempty from ⟨0,hz⟩) (show M - (B - A) < M by linarith)
  refine ⟨M,W,A-s,le_csSup hu hz,?_,hW,d,?_,by linarith⟩
  · intro V hv dv u v
    exact le_csSup hu ⟨V,hv,dv,u,v,rfl⟩
  · intro t ht
    rw [he,le_sub_iff_add_le']
    exact ha _ (.insert hW d b c ht)

end ProjectiveMomentLifting.Block
