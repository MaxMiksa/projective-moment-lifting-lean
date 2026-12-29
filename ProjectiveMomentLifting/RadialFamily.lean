import ProjectiveMomentLifting.RadialReproduce
noncomputable section
namespace ProjectiveMomentLifting.Radial
open MeasureTheory Haar Grouped ProjectiveModel Borel
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
local notation "G" => unitary (E →L[𝕜] E)
local notation "ip" => @inner 𝕜 E _

omit [BorelSpace E] in
lemma kernel_family (d n : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∃ S : Set C(G,ℝ), IsCompact S ∧
      (∀ y : E, ‖y‖ = 1 →
        (⟨fun u => |K d n (h c y u)|, ((K_cont d n).comp (h_cont c y)).abs⟩ : C(G,ℝ)) ∈ S) ∧
      (∀ y z : E, ‖y‖ = 1 → ‖z‖ = 1 →
        (⟨fun u => K d n (h c y u)*ψ (h c z u),
          ((K_cont d n).comp (h_cont c y)).mul (hψ.comp (h_cont c z))⟩ : C(G,ℝ)) ∈ S) := by
  have j : Continuous (fun r : G × G => h c (sample c r.1) r.2) :=
    (((sample_cont c).comp continuous_fst).inner ((sample_cont c).comp continuous_snd)).norm.pow 2
  let A : C(G × G,ℝ) :=
    ⟨fun r => |K d n (h c (sample c r.1) r.2)|,((K_cont d n).comp j).abs⟩
  let B : C((G × G) × G,ℝ) :=
    ⟨fun r => K d n (h c (sample c r.1.1) r.2)*ψ (h c (sample c r.1.2) r.2),
    ((K_cont d n).comp (j.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).mul
      (hψ.comp (j.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  have sur (y : E) (hy : ‖y‖ = 1) : ∃ u : G, sample c u = y :=
    ⟨rotation 𝕜 (c.ha.trans hy.symm),rotation_self _⟩
  refine ⟨Set.range A.curry ∪ Set.range B.curry,
    (isCompact_range A.curry.continuous).union (isCompact_range B.curry.continuous),?_,?_⟩
  · intro y hy
    obtain ⟨u,rfl⟩ := sur y hy
    exact Or.inl ⟨u,rfl⟩
  · intro y z hy hz
    obtain ⟨u,rfl⟩ := sur y hy
    obtain ⟨v,rfl⟩ := sur z hz
    exact Or.inr ⟨(u,v),rfl⟩

omit [BorelSpace E] in
lemma frame_error {k n : ℕ} (x : Fin k → G) (w : Fin k → ℝ) {ψ : ℝ → ℝ}
    (y : E) (z : Y) (ε : ℝ)
    (hs : ∀ j, |(∑ i, w i*(K p.d n (h c y (x i))*ψ (h c (z.val j) (x i)))) -
      J c (K p.d n) ψ y (z.val j)| ≤ ε/p.d) :
    |(∑ i, w i*K p.d n (h c y (x i))*(∑ j, ψ (h c (z.val j) (x i)))) -
      ∑ j, J c (K p.d n) ψ y (z.val j)| ≤ ε := by
  simp_rw [Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hs i)).trans ?_)
  have h : 0 < (p.d:ℝ) := zero_lt_one.trans (dim_gt p)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ h.ne']
