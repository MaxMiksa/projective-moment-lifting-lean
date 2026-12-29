import ProjectiveMomentLifting.LocalFitOperator

/-!
# Fitting on the span of paired observations

The feature map need only realize the squared overlap on unit vectors.
A single operator controls all subset sums in its eigenbasis. Applying
the small trace bound separately to the two signs gives a logarithmic
squared norm, and the same vector works on both halves of the sample.
-/

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open MeasureTheory SharpDensity Positive Density Rates Module Real
open scoped InnerProductSpace Classical
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

lemma spectral_norm [Fintype ι] {h : E → ℝ} {M : ℕ} (ht : SmallTrace 𝕜 h M)
    {x : ι → E} (hx : Orthonormal 𝕜 x) (hm : Fintype.card ι ≤ M)
    (p : ι → ℝ) (he : ∀ s : Finset ι, |∑ i ∈ s, (h (x i) - p i)| ≤ 3) :
    ∑ i, p i ^ 2 ≤ 2 * 153^2 * (1 + log (M:ℝ)) := by
  apply spectral_bound p hm
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have ho : Orthonormal 𝕜 (fun i => x (e i)) :=
    hx.comp (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  have hsum := ht _ (s.card_le_univ.trans hm) _ ho
  rw [e.sum_comp (fun j : s => h (x j)),
    ← Finset.sum_subtype s (fun _ => Iff.rfl) (fun j => h (x j))] at hsum
  have ha := he s
  rw [Finset.sum_sub_distrib] at ha
  have hc : 1 ≤ √(s.card:ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Finset.card_pos.mpr hs
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hsum).1,(abs_le.mp hsum).2]

lemma represent [Fintype ι] {P : E → Z}
    (hp : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ⟪P x,P y⟫_ℝ = ‖⟪x,y⟫_𝕜‖ ^ 2)
    {x : ι → E} (hx : Orthonormal 𝕜 x) (p : ι → ℝ) :
    ∃ w : Z, ‖w‖^2 = ∑ i, p i ^ 2 ∧
      ∀ y, ‖y‖ = 1 → ⟪w,P y⟫_ℝ = ∑ i, p i * ‖⟪x i,y⟫_𝕜‖ ^ 2 := by
  let w := ∑ i, p i • P (x i)
  have hw (y : E) (hy : ‖y‖ = 1) :
      ⟪w,P y⟫_ℝ = ∑ i, p i * ‖⟪x i,y⟫_𝕜‖ ^ 2 := by
    unfold w
    rw [sum_inner]
    simp_rw [real_inner_smul_left,fun i => hp _ _ (hx.1 i) hy]
  refine ⟨w,?_,hw⟩
  rw [← real_inner_self_eq_norm_sq]
  change ⟪w,∑ i, p i • P (x i)⟫_ℝ = _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right,hw _ (hx.1 i)]
  simp [orthonormal_iff_ite.mp hx, apply_ite norm,pow_two]

variable [FiniteDimensional 𝕜 E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
theorem fits {N : ℕ} {P : E → Z} {h : E → ℝ} {c : ℝ}
    (hp : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ⟪P x,P y⟫_ℝ = ‖⟪x,y⟫_𝕜‖ ^ 2)
    (hm : @Measurable E ℝ (borel E) _ h)
    (hu : ∀ x, ‖x‖ = 1 → |h x| ≤ 4)
    (hf : Positive.Frames 𝕜 (Fin (Module.finrank 𝕜 E)) h c 1)
    (ht : SmallTrace 𝕜 h (Rates.rankCap N))
    (hn : Rates.admissible (Module.finrank 𝕜 E) N)
    {X : Type*} (v : X → E) (hv : ∀ x, ‖v x‖ = 1) :
    Empirical.Fits (P ∘ v) (h ∘ v) N (2 + Rates.slack (Module.finrank 𝕜 E) N) := by
  intro l hl
  let y : Fin l.length × Bool → E := fun i =>
    if i.2 then v (l.get i.1).1 else v (l.get i.1).2
  let S := Submodule.span 𝕜 (Set.range y)
  have hy (i) : y i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hdim : finrank 𝕜 S ≤ rankCap N := by
    apply (finrank_range_le_card (R := 𝕜) y).trans
    simp [hl,rankCap,mul_comm]
  have hpos : 0 < finrank 𝕜 S := by
    let j : Fin l.length := ⟨0,hl.symm ▸ hn.1⟩
    apply finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨_,hy (j,true)⟩,?_⟩
    intro hzero
    have hnorm : ‖v (l.get j).1‖ = 0 := congrArg norm
      (congrArg (fun t : S => t.val) hzero) |>.trans (norm_zero)
    rw [hv] at hnorm
    exact one_ne_zero hnorm
  obtain ⟨F,a,c',hz,hb,he,hr⟩ := projected S hm hu hf
  obtain ⟨u,p,hs,hfit⟩ := eigen_fit hr hpos hdim hn hz hb a
  let x := fun i => (u i : E)
  have hx : Orthonormal 𝕜 x := ⟨u.norm_eq_one,fun _ _ hij => u.orthonormal.2 hij⟩
  obtain ⟨w,hw,hw'⟩ := represent hp hx p
  have hpoint (i) : |h (y i) - ⟪w,P (y i)⟫_ℝ| ≤ 2 + slack (finrank 𝕜 E) N := by
    have hi : ‖y i‖ = 1 := by unfold y; split <;> apply hv
    let z : S := ⟨_, hy i⟩
    have h := hfit z hi
    rw [he z hi,sub_add_cancel] at h
    rw [hw' _ hi]
    exact h
  refine ⟨w,?_,?_⟩
  · rw [hw,← show (rankCap N:ℝ) = 2*(N:ℝ) by simp [rankCap]]
    apply spectral_norm ht hx (by simpa using hdim)
    intro s
    have hs' := hs s
    simp_rw [fun i => he (u i) (u.norm_eq_one i),sub_add_cancel] at hs'
    exact hs'.trans (by linarith [hn.2.2.2])
  · intro t ht'
    obtain ⟨j,rfl⟩ := List.get_of_mem ht'
    exact ⟨hpoint (j,true),hpoint (j,false)⟩

end ProjectiveMomentLifting.LocalFit
