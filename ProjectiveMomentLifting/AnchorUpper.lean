import ProjectiveMomentLifting.AnchorDual

/-! Move the anchor before subtracting the midpoint. The limiting
argument uses only infima of bounded real sets, not attainment. -/
noncomputable section
namespace ProjectiveMomentLifting.Anchor
open MeasureTheory Realized Measured Coordinates Grouped Borel
open scoped Haar ComplexConjugate BoundedContinuousFunction
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "U" => Coordinates.Unit E
local notation "A" => unitary (E →L[𝕜] E)
local notation "Z" => (Fin p.d → E)
local notation "ip" => @inner 𝕜 E _

theorem one_side {Y : Type*} [Nonempty Y] (s : Y → ℝ) {B C z : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : ∀ y, |s y| ≤ B)
    (h : ∀ t R : ℝ, 0 ≤ R → (∀ y, |s y - t| ≤ R) → ∀ y, |z - s y| ≤ C * R) :
    z ≤ max 1 (C-1) * B := by
  let m := sInf (Set.range s)
  have lo : -B ≤ m := le_csInf (Set.range_nonempty s)
    (by rintro _ ⟨y,rfl⟩; exact (abs_le.mp (hb y)).1)
  have lm (y) : m ≤ s y := csInf_le
    ⟨-B,by rintro _ ⟨x,rfl⟩;exact (abs_le.mp (hb x)).1⟩ (Set.mem_range_self y)
  have hi : m ≤ B := (lm (Classical.arbitrary Y)).trans (abs_le.mp (hb _)).2
  have k : z - C*((B-m)/2) ≤ m := by
    apply le_csInf (Set.range_nonempty s)
    rintro _ ⟨y,rfl⟩
    have t := h ((B+m)/2) ((B-m)/2) (by linarith) (fun i => abs_le.mpr
      ⟨by linarith [lm i],by linarith [(abs_le.mp (hb i)).2]⟩) y
    linarith [(abs_le.mp t).2]
  rcases le_total C 2 with h'|h'
  · rw [max_eq_left (by linarith : C-1 ≤ 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hi)]
  · rw [max_eq_right (by linarith : 1 ≤ C-1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ B+m by linarith)]

theorem both_sides {Y : Type*} [Nonempty Y] (s : Y → ℝ) {B C z : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : ∀ y, |s y| ≤ B)
    (h : ∀ t R : ℝ, 0 ≤ R → (∀ y, |s y - t| ≤ R) → ∀ y, |z - s y| ≤ C * R) :
    |z| ≤ max 1 (C-1)*B := by
  refine abs_le.mpr ⟨neg_le.mp ?_,one_side s hB hC hb h⟩
  apply one_side (fun y => -s y) hB hC (fun y => by rw [abs_neg];exact hb y)
  intro t R hR ht y
  rw [show -z - -s y = -(z-s y) by ring,abs_neg]
  exact h (-t) R hR (fun i => by
    rw [show s i - -t = -(-s i - t) by ring,abs_neg];exact ht i) y

variable [MeasurableSpace E] [BorelSpace E]
def sums (f : E → ℝ) (v : A) : ℝ := ∑ i, f (v.val (b i))

theorem fixed (u : A) {C : ℝ} (h : ∀ a, budget b u a C) (a : Iso p.d (feature b))
    {f : E → ℝ} (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    (hs : ∀ x (z : 𝕜), z ≠ 0 → f (z • x) = f x)
    {t R : ℝ} (hR : 0 ≤ R) (ht : ∀ v : A, |sums b f v - t| ≤ R) :
    |p.d * (∫ x, f (vec x) ∂a.law) - sums b f u| ≤ (p.d:ℝ)*C*R := by
  letI := FiniteDimensional.proper 𝕜 E
  obtain ⟨r,hr,hM,he⟩ := reader b hm hb hs
  let q := fun z => r z - t / p.d
  have hq : Measurable q := hr.sub measurable_const
  have hq' (z) : |q z| ≤ M + |t/p.d| :=
    (abs_sub _ _).trans (add_le_add (hM _) le_rfl)
  have hd' : 0 < (p.d:ℝ) := by exact_mod_cast hd p
  have e (v : A) : Prices.values (frame b) q v = sums b f v - t := by
    unfold Prices.values q frame
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hd'.ne']
    rfl
  have hh := Prices.bound _ _ _ (fun i => (frame_cont b i).measurable) (h a)
    hq hq' hR (fun y => by rw [e];exact ht y)
  have ha : (∫ z, q z ∂law b a) = (∫ x, f (vec x) ∂a.law) - t/p.d := by
    unfold q
    rw [integral_sub (Prices.integrable hr hM _) (integrable_const _),
      integral_const,law_eval b a hr]
    simp [he]
  rw [ha] at hh
  have hk := mul_le_mul_of_nonneg_left hh hd'.le
  rw [show ∀ x : ℝ, (p.d:ℝ) * |x| = |(p.d:ℝ) * x| from fun x => by rw [abs_mul,abs_of_pos hd'],
    mul_sub,mul_sub,mul_div_cancel₀ _ hd'.ne',base_eval b u hq,e,sub_sub_sub_cancel_right] at hk
  simpa [abs_of_pos hd',mul_assoc] using hk

theorem moving (u : A) {C : ℝ} (h : ∀ a, budget b u a C) (a : Iso p.d (feature b))
    {f : E → ℝ} (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    (hs : ∀ x (z : 𝕜), z ≠ 0 → f (z • x) = f x)
    {t R : ℝ} (hR : 0 ≤ R) (ht : ∀ v : A, |sums b f v - t| ≤ R) (v : A) :
    |p.d * (∫ x, f (vec x) ∂a.law) - sums b f v| ≤ (p.d:ℝ)*C*R := by
  let w := v*u⁻¹
  let a' := a.push (act w⁻¹).toEquiv (act w⁻¹).continuous.measurable (invariant b _)
  let g := fun x => f (w.val x)
  have hg : Measurable g := hm.comp w.val.continuous.measurable
  have hgs : ∀ x (z : 𝕜), z ≠ 0 → g (z • x) = g x := by
    intro x z hz
    unfold g
    rw [map_smul,hs _ _ hz]
  have he (y : A) : sums b g y = sums b f (w*y) := rfl
  have hh := fixed b u h a' hg (fun x => hb _) hgs hR (fun y => by rw [he];exact ht _)
  have hf : (∫ x, g (vec x) ∂a'.law) = ∫ x, f (vec x) ∂a.law := by
    have hgm : Measurable (fun x : U => g (vec x)) := hg.comp vec_cont.measurable
    exact (integral_map (act w⁻¹).continuous.measurable.aemeasurable
      hgm.aestronglyMeasurable).trans (integral_congr_ae (Filter.Eventually.of_forall fun x => by
        change f ((w*w⁻¹).val (vec x)) = f (vec x)
        rw [mul_inv_cancel];rfl))
  rw [hf,he,show w*u = v by simp [w]] at hh
  exact hh

theorem homogeneous (u : A) {C : ℝ} (h : ∀ a, budget b u a C) :
    GammaBounds.Bound 𝕜 E p.d (max 1 ((p.d:ℝ)*C-1)) := by
  intro f hf hs hm B hB hu ι w hw
  obtain ⟨M,hM⟩ := hm
  have hf' : Measurable f := by rw [← BorelSpace.measurable_eq (α := E)] at hf; exact hf
  let a := Families.isotropic_of_frame b hw
  have hC : 0 ≤ C := Prices.nonneg _ _ _ (h a)
  have hh : ∀ y, |sums b f y| ≤ B := fun y => hu (b.map (unitary.linearIsometryEquiv y))
  have hi : Integrable (fun x : U => f (vec x)) (Measure.sum (Families.atoms b w)) := by
    haveI := Families.probability b hw
    exact Prices.integrable (hf'.comp vec_cont.measurable) (fun _ => hM _) _
  have eq (i) : ‖w i‖^2 * f (w i) = ‖w i‖^2 * f (vec (Families.ray b (w i))) := by
    by_cases hz : w i = 0
    · simp [hz]
    rw [Families.ray,dif_neg hz]
    exact congrArg (‖w i‖^2 * ·) (hs _ _ (inv_ne_zero (by simp [hz]))).symm
  simp_rw [eq]
  rw [(Families.evaluation b hi).tsum_eq]
  exact both_sides _ hB (by positivity : 0 ≤ (p.d:ℝ)*C) hh
    (fun _ _ hR ht => moving b u h a hf' hM hs hR ht)

end ProjectiveMomentLifting.Anchor
