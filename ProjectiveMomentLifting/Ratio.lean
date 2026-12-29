import ProjectiveMomentLifting.GammaBounds
import ProjectiveMomentLifting.Growth

/-! Nonnegative fixed-target tests control signed directions, including
directions with identically zero basis sums. -/
noncomputable section
namespace ProjectiveMomentLifting.Ratio
open MeasureTheory Simplex

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {d : ℕ} {G : ℝ}

def Target (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (d : ℕ) (G : ℝ) :=
  ∀ (f : E → ℝ) (η : ℝ) {n : ℕ} (v : Fin n → E),
    @Measurable _ ℝ (borel E) _ f → (∀ x, 0 ≤ f x) →
    (∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x) → 0 < η →
    IsLUB (Set.range fun b : OrthonormalBasis (Fin d) 𝕜 E => |(∑ i, f (b i))-1|) η →
    IsParseval 𝕜 v → |(∑ i, ‖v i‖^2*f (v i))-1| / η ≤ G

theorem target (h : Extrema.gamma 𝕜 d ≤ (G : EReal)) :
    Target 𝕜 (plane 𝕜 d) d G := by
  intro f η n v hm hp hs he hl hv
  rw [← tsum_fintype]
  apply EReal.coe_le_coe_iff.mp
  exact le_trans (le_sSup (s := {r | ∃ (f : plane 𝕜 d → ℝ) (η : ℝ) (ι : Type)
    (_ : Countable ι) (w : ι → plane 𝕜 d), @Measurable _ ℝ (borel (plane 𝕜 d)) _ f ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x) ∧
    0 < η ∧ IsLUB (Extrema.errors 𝕜 d f) η ∧ IsParseval 𝕜 w ∧
    r = ((|(∑' i, ‖w i‖ ^ 2 * f (w i)) - 1| / η : ℝ) : EReal)})
    ⟨f,η,Fin n,inferInstance,v,hm,hp,hs,he,hl,hv,rfl⟩) h

theorem positive_error (ht : Target 𝕜 E d G) (hg : 0 ≤ G) (hd : 0 < d)
    (f : E → ℝ) (hm : @Measurable _ ℝ (borel E) _ f)
    (hs : ∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x)
    {M R : ℝ} (hb : ∀ x, |f x| ≤ M)
    (hu : ∀ b : OrthonormalBasis (Fin d) 𝕜 E, |∑ i, f (b i)| ≤ R)
    (b : OrthonormalBasis (Fin d) 𝕜 E) (hx : (∑ i, f (b i)) ≠ 0)
    {n : ℕ} (v : Fin n → E) (hv : IsParseval 𝕜 v) :
    |∑ i, ‖v i‖^2*f (v i)| ≤ G*R := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hp : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  let D := (d:ℝ)*(M+1)
  have hD : 0 < D := by unfold D; positivity
  let g := fun x => (f x + (M+1))/D
  let s := fun c : OrthonormalBasis (Fin d) 𝕜 E => |(∑ i, g (c i))-1|
  have he (c : OrthonormalBasis (Fin d) 𝕜 E) : s c = |∑ i, f (c i)| / D := by
    unfold s g
    rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,add_div,div_self hD.ne',add_sub_cancel_right,abs_div,
      abs_of_pos hD]
  have hu' (c) : s c ≤ R / D := by rw [he];exact div_le_div_of_nonneg_right (hu c) hD.le
  have lub := isLUB_csSup (show (Set.range s).Nonempty from ⟨s b,Set.mem_range_self b⟩) (show BddAbove (Set.range s) from
    ⟨R / D,by rintro _ ⟨c,rfl⟩; exact hu' c⟩)
  have hη : 0 < sSup (Set.range s) := by
    have ha := lub.1 (Set.mem_range_self b)
    rw [he] at ha
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hx) hD) ha
  have ht' := ht g _ v (((show Measurable f from hm).add measurable_const).div_const D)
    (fun x => div_nonneg (by linarith [(abs_le.mp (hb x)).1]) hD.le)
    (fun x a ha => by simp only [g,hs x a ha]) hη lub hv
  rw [div_le_iff₀ hη] at ht'
  have he' : (∑ i, ‖v i‖^2*g (v i))-1 = (∑ i, ‖v i‖^2*f (v i))/D := by
    have tr := (trace 𝕜 hv b).tsum_eq
    rw [tsum_fintype] at tr
    unfold g
    simp_rw [← mul_div_assoc,mul_add _ (f _) (M+1)]
    rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,tr,add_div,div_self hD.ne',
      add_sub_cancel_right]
  rw [he',abs_div,abs_of_pos hD] at ht'
  have hn := ht'.trans (mul_le_mul_of_nonneg_left
    (lub.2 (show R/D ∈ upperBounds (Set.range s) by rintro _ ⟨c,rfl⟩; exact hu' c)) hg)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hD] at hn
  exact hn

theorem signed (ht : Target 𝕜 E d G) (hg : 0 ≤ G) (hd : 0 < d)
    (f : E → ℝ) (hm : @Measurable _ ℝ (borel E) _ f)
    (hs : ∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x)
    {M R : ℝ} (hb : ∀ x, |f x| ≤ M)
    (hu : ∀ b : OrthonormalBasis (Fin d) 𝕜 E, |∑ i, f (b i)| ≤ R)
    (b : OrthonormalBasis (Fin d) 𝕜 E) {n : ℕ} (v : Fin n → E) (hv : IsParseval 𝕜 v) :
    |∑ i, ‖v i‖^2*f (v i)| ≤ G*R := by
  by_cases e : ∃ c : OrthonormalBasis (Fin d) 𝕜 E, (∑ i, f (c i)) ≠ 0
  · exact positive_error ht hg hd f hm hs hb hu e.choose e.choose_spec v hv
  push_neg at e
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have ha : 0 ≤ R := (abs_nonneg _).trans (hu b)
  have tr := (trace 𝕜 hv b).tsum_eq
  rw [tsum_fintype] at tr
  have step (δ : ℝ) (hδ : 0 < δ) :
      |∑ i, ‖v i‖^2*f (v i)| ≤ (G+1)*d*δ := by
    let g := fun x => f x + δ
    have he (c : OrthonormalBasis (Fin d) 𝕜 E) : (∑ i, g (c i)) = d*δ := by
      simp [g,Finset.sum_add_distrib,e]
    have hp : 0 < (d:ℝ)*δ := by positivity
    have h := positive_error ht hg hd g ((show Measurable f from hm).add measurable_const)
      (fun x a ha => by simp [g,hs x a ha])
      (M := M+|δ|) (fun x => (abs_add_le _ _).trans (add_le_add (hb x) le_rfl))
      (R := d*δ) (fun c => by rw [he,abs_of_pos hp]) b (by rw [he];exact hp.ne') v hv
    simp only [g,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,tr] at h
    rw [abs_le] at h ⊢
    constructor <;> nlinarith
  let A := (G+1)*d
  have hp : 0 < A := by unfold A;positivity
  by_contra! bad
  have hpos := lt_of_le_of_lt (mul_nonneg hg ha) bad
  have h := step _ (div_pos hpos (show 0 < 2*A by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < 2*A by positivity)] at h
  change _ ≤ A * _ at h
  nlinarith [mul_pos hp hpos]

end ProjectiveMomentLifting.Ratio
