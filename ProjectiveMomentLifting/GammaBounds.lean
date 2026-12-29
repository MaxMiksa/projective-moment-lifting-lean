import ProjectiveMomentLifting.Concrete
import ProjectiveMomentLifting.Extrema
import ProjectiveMomentLifting.Reflection

/-! From homogeneous estimates to the fixed-target Borel supremum.
Centering is performed before summation, including on infinite families. -/

noncomputable section
namespace ProjectiveMomentLifting.GammaBounds
open MeasureTheory Simplex Borel Measured Coordinates
open scoped Haar
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] {d : ℕ}
local notation "X" => Coordinates.Unit E

def Bound (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (d : ℕ) (C : ℝ) :=
  ∀ (f : E → ℝ), @Measurable _ ℝ (borel E) _ f → (∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x) →
    (∃ M : ℝ, ∀ y, |f y| ≤ M) → ∀ B : ℝ, 0 ≤ B →
    (∀ b : OrthonormalBasis (Fin d) 𝕜 E, |∑ i, f (b i)| ≤ B) →
    ∀ {ι : Type} (w : ι → E), IsParseval 𝕜 w → |∑' i, ‖w i‖^2 * f (w i)| ≤ C*B

omit [CompleteSpace E] in
theorem center (hd : 3 ≤ d) (hdim : Module.finrank 𝕜 E = d)
    (b₀ : OrthonormalBasis (Fin d) 𝕜 E) {C : ℝ} (h : Bound 𝕜 E d C)
    (f : E → ℝ) (η : ℝ) {ι : Type} (w : ι → E)
    (hm : @Measurable _ ℝ (borel E) _ f) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x) (hη : 0 < η)
    (hu : ∀ b : OrthonormalBasis (Fin d) 𝕜 E, |(∑ i, f (b i))-1| ≤ η)
    (hw : IsParseval 𝕜 w) : |(∑' i, ‖w i‖^2*f (w i))-1| / η ≤ C := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hb (b : OrthonormalBasis (Fin d) 𝕜 E) : |(∑ i, f (b i))-1| ≤ η :=
    hu b
  have hp (x : E) (hx : ‖x‖ = 1) : f x ≤ 1+η := by
    let j : Fin d := ⟨0,by omega⟩
    obtain ⟨b,he⟩ := Positive.basis_through (𝕜 := 𝕜) (E := E) (ι := Fin d) (x := x)
      (hdim.trans (Fintype.card_fin d).symm) j hx
    have hl : f (b j) ≤ ∑ i, f (b i) :=
      Finset.single_le_sum (f := fun i => f (b i)) (fun i _ => hf _) (Finset.mem_univ _)
    rw [he] at hl
    linarith [(abs_le.mp (hb b)).2]
  let g := fun x => f x - 1 / (d:ℝ)
  have hg : ∀ x (a : 𝕜), a ≠ 0 → g (a • x) = g x := fun x a ha => by
    simp only [g,hs x a ha]
  have hg' : ∃ M : ℝ, ∀ x, |g x| ≤ M := by
    refine ⟨1+η+|f 0|+|1/(d:ℝ)|,fun x => (abs_sub _ _).trans
      (add_le_add (show |f x| ≤ 1+η+|f 0| from ?_) le_rfl)⟩
    rw [abs_of_nonneg (hf _)]
    by_cases hx : x = 0
    · rw [hx]; linarith [le_abs_self (f 0)]
    have hl := hp _ (norm_smul_inv_norm (𝕜 := 𝕜) hx)
    rw [hs _ _ (inv_ne_zero (by simp [hx]))] at hl
    linarith [abs_nonneg (f 0)]
  have he (b : OrthonormalBasis (Fin d) 𝕜 E) : |∑ i, g (b i)| ≤ η := by
    simpa [g,Finset.sum_sub_distrib,hn] using hb b
  have ht := h g ((show Measurable f from hm).sub measurable_const) hg hg' η hη.le he w hw
  obtain ⟨M,hM⟩ := hg'
  have tr := Simplex.trace 𝕜 hw b₀
  have htr := tr.mul_right (1/(d:ℝ))
  rw [mul_one_div,div_self hn] at htr
  have sm : Summable (fun i => ‖w i‖^2*g (w i)) := by
    apply Summable.of_norm_bounded _ (tr.mul_right M).summable
    intro i
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (sq_nonneg _)
  have ha := sm.hasSum.add htr
  have eq (i) : ‖w i‖^2*g (w i) + ‖w i‖^2*(1/(d:ℝ)) = ‖w i‖^2*f (w i) := by
    unfold g; ring
  simp_rw [eq] at ha
  rw [div_le_iff₀ hη,ha.tsum_eq,add_sub_cancel_right]
  exact ht

omit [CompleteSpace E] in
theorem supremum (hd : 3 ≤ d)
    (b₀ : OrthonormalBasis (Fin d) 𝕜 E) {C : ℝ} (h : Bound 𝕜 E d C) :
    sSup {r | ∃ (f : E → ℝ) (η : ℝ) (ι : Type) (_ : Countable ι) (w : ι → E),
    @Measurable _ ℝ (borel E) _ f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x) ∧
    0 < η ∧ IsLUB (Set.range fun b : OrthonormalBasis (Fin d) 𝕜 E => |(∑ j, f (b j)) - 1|) η ∧ IsParseval 𝕜 w ∧
    r = ((|(∑' i, ‖w i‖ ^ 2 * f (w i)) - 1| / η : ℝ) : EReal)} ≤ (C : EReal) := by
  apply sSup_le
  rintro _ ⟨f,η,ι,_,w,hm,hf,hs,hη,hu,hw,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (center hd (by simpa using Module.finrank_eq_card_basis b₀.toBasis) b₀
    h f η w hm hf hs hη (fun b => hu.1 ⟨b,rfl⟩) hw)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem fix_target (hd : 3 ≤ d) {C : ℝ} (h : Bound 𝕜 (plane 𝕜 d) d C) :
    Extrema.gamma 𝕜 d ≤ (C : EReal) := by
  unfold Extrema.gamma Extrema.errors
  exact supremum (𝕜 := 𝕜) (E := plane 𝕜 d) hd (Simplex.basis 𝕜 d) h

variable {p : Grouped.Plan}

theorem grouped_bound (b : OrthonormalBasis (Fin p.d) 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = p.a) :
    Bound 𝕜 E p.d ((p.d:ℝ)*(2*p.L)+1) := by
  intro f hm hs hb B hB hr ι w hw
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨M,hM⟩ := hb
  let g := pack (f ∘ vec) ((show Measurable f from hm).comp vec_cont.measurable) M (fun x => hM _)
  have hv (i) : ‖w i‖^2 * f (w i) = ‖w i‖^2 * value g (Families.ray b (w i)) := by
    by_cases hi : w i = 0
    · simp [hi]
    change _ = _ * f (vec (Families.ray b (w i)))
    rw [Families.ray,dif_neg hi]
    exact congrArg (‖w i‖^2 * ·) (hs _ _ (inv_ne_zero (by simp [hi]))).symm
  have hS : ‖Concrete.S b g‖ ≤ B := by
    apply uniform_bound _ hB
    intro y
    rw [Concrete.S,Kernels.sumMap_eval,Real.norm_eq_abs]
    exact hr (b.map (unitary.linearIsometryEquiv y))
  haveI := Families.probability b hw
  simp_rw [hv]
  rw [(Families.evaluation b (integrable_value g (Measure.sum (Families.atoms b w)))).tsum_eq]
  refine (Concrete.estimate b hn (Families.isotropic_of_frame b hw) g).trans
    (mul_le_mul_of_nonneg_left hS ?_)
  have := zero_le_one.trans p.bounds.1
  positivity

theorem grouped_gamma (p : Grouped.Plan) (hn : GammaRatio.shape 𝕜 = p.a) :
    Extrema.gamma 𝕜 p.d ≤ (((p.d:ℝ)*(2*p.L)+1 : ℝ) : EReal) :=
  fix_target (by have := p.valid; omega)
    (grouped_bound (p := p) (Simplex.basis 𝕜 p.d) hn)

end ProjectiveMomentLifting.GammaBounds
