import ProjectiveMomentLifting.Haar

noncomputable section
namespace ProjectiveMomentLifting.Equal
open Set Filter Topology

variable {X Z : Type*} [NormedAddCommGroup Z]
  {P F : X → Z} {k l : ℕ} {z w : Z}

/-- A block can be placed away from any previously chosen finite family. -/
def Block (P F : X → Z) (k : ℕ) (z : Z) : Prop :=
  ∀ s : Finset Z, ∃ y : Fin k → X,
    Function.Injective (P ∘ y) ∧ (∀ i, P (y i) ∉ s) ∧ ∑ i, F (y i) = z

theorem packBlock {ι : Type} [Fintype ι] (hc : Fintype.card ι = k)
    (s : Finset Z) (y : ι → X)
    (hi : Function.Injective (P ∘ y)) (ha : ∀ i, P (y i) ∉ s)
    (he : ∑ i, F (y i) = z) :
    ∃ v : Fin k → X, Function.Injective (P ∘ v) ∧
      (∀ i, P (v i) ∉ s) ∧ ∑ i, F (v i) = z := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨y ∘ e, hi.comp e.injective, fun i => ha _, (e.sum_comp (fun j => F (y j))).trans he⟩

theorem Block.zero : Block P F 0 0 := by
  intro s
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

theorem Block.add (a : Block P F k z) (b : Block P F l w) : Block P F (k+l) (z+w) := by
  classical
  intro s
  obtain ⟨u,hu,au,eu⟩ := a s
  obtain ⟨v,hv,av,ev⟩ := b (s ∪ Finset.univ.image (P ∘ u))
  have sep (i j) : P (u i) ≠ P (v j) := fun h => av j
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
  refine packBlock (by simp) s (Sum.elim u v) ?_ ?_ ?_
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hu h)
    · exact (sep i j h).elim
    · exact (sep j i h.symm).elim
    · exact congrArg Sum.inr (hv h)
  · rintro (i|i)
    · exact au _
    · exact fun h => av i (Finset.mem_union_left _ h)
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) eu ev

theorem blockSum {ι : Type*} (s : Finset ι) (f : ι → Z)
    (h : ∀ i ∈ s, Block P F k (f i)) : Block P F (s.card*k) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Block.zero (P := P) (F := F))
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi, add_mul, one_mul, add_comm, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem avoid {a : ℝ} (s : Finset ℝ) : ∀ᶠ t in 𝓝[<] a, t ∉ s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have hn : ∀ᶠ t in 𝓝[<] a, t ≠ i := by
      by_cases h : a = i
      · subst i
        exact (eventually_mem_nhdsWithin).mono fun _ h => ne_of_lt h
      exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
    filter_upwards [hn,ih] with t ht hs
    simp [ht,hs]

variable [NormedSpace ℝ Z]

theorem blockRadius [FiniteDimensional ℝ Z]
    (h : ∀ x : X, ∀ t : ℝ, |t| < 1 → Block P F k (t • F x)) :
    ∃ (n : ℕ) (δ : ℝ), 0 < δ ∧ ∀ z ∈ Submodule.span ℝ (range F),
      ‖z‖ < δ → Block P F n z := by
  classical
  obtain ⟨s, hs, he, hi⟩ := exists_linearIndependent ℝ (range F)
  letI := hi.finite
  letI := Fintype.ofFinite s
  let W := Submodule.span ℝ (range (Subtype.val : s → Z))
  let c : Basis s ℝ W := Basis.span hi
  have small : ∀ᶠ u : W in 𝓝 0, ∀ i : s, |c.coord i u| < 1 := by
    apply eventually_all.mpr
    intro i
    exact ((c.coord i).continuous_of_finiteDimensional.abs.continuousAt).eventually
      (gt_mem_nhds (by simp))
  obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨(Finset.univ : Finset s).card * k, δ, hd, ?_⟩
  intro z hz hn
  have hz' : z ∈ W := by simpa [W, he] using hz
  let u : W := ⟨z,hz'⟩
  have hu : ∀ i : s, |c.coord i u| < 1 := hb (show u ∈ Metric.ball (0 : W) δ by
    rw [Metric.mem_ball, dist_zero_right]; exact hn)
  have eq : ∑ i : s, c.coord i u • (i : Z) = z := by
    have e := congrArg (fun v : W => (v : Z)) (c.sum_repr u)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    exact congrArg (fun v : Z => c.coord i u • v) (Basis.span_apply hi i).symm
  rw [← eq]
  apply blockSum
  intro i _
  obtain ⟨x,hx⟩ := hs i.property
  rw [← hx]
  exact h x _ (hu i)

end ProjectiveMomentLifting.Equal
