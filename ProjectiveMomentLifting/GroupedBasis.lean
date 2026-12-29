import ProjectiveMomentLifting.OrbitLaw

/-! Basis averages for all admissible dimensions, including residual singleton slots. -/
noncomputable section
namespace ProjectiveMomentLifting.GroupedBasis

open MeasureTheory Grouped Transfer Haar

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]

local notation "D" => (Module.finrank 𝕜 E : ℝ)
local notation "ip" => @inner 𝕜 E _

section Borel

variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
/-- Long groups of size m+1 together with singleton groups, padded by z zeros. -/
theorem two_sizes {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    {k r z m : ℕ} {α : ℝ} (hα : 0 < α) (hc : 2 ≤ k+r)
    (hsum : k+r+z = Module.finrank 𝕜 E) (hsize : k*(m+1)+r = Module.finrank 𝕜 E + m) :
    basisMean 𝕜 f ((z : ℝ) * profile 𝕜 x w f 0 +
      ((k : ℝ) * (∫ t, profile 𝕜 x w f t ∂Beta.law (α+m*α) ((D-1)*α)) +
       (r : ℝ) * (∫ t, profile 𝕜 x w f t ∂Beta.law α ((D-1)*α+m*α)))) := by
  let e : Fin k ⊕ Fin r ≃ Fin (k+r) := finSumFinEquiv
  let s := Dirichlet.shapes k r m α ∘ e.symm
  have hs (i) : 0 < s i := Dirichlet.shapes_pos hα _
  have ht : Dirichlet.total s = D * α + m*α :=
    (Equiv.sum_comp e.symm (Dirichlet.shapes k r m α)).trans (Dirichlet.shapes_total hsize)
  let F := profile 𝕜 x w f
  let J := fun u => ∫ t, F t ∂Beta.law u (Dirichlet.total s - u)
  have h := OrbitLaw.dirichlet_basis hx hw ho hp hf hb hsum hc s hs
  change basisMean 𝕜 f ((z:ℝ)*F 0 + ∑ i, J (s i)) at h
  rw [← Equiv.sum_comp e (fun i => J (s i)), Fintype.sum_sum_type] at h
  have he : D * α + m*α - (α + m*α) = (D-1)*α := by ring
  have he' : D * α + m*α - α = (D-1)*α + m*α := by ring
  simp only [J, ht] at h
  simp only [s, Function.comp_apply, Equiv.symm_apply_apply, Dirichlet.shapes,
    Sum.elim_inl, Sum.elim_inr, he, he', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem grouped_basis {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (p : Plan) (hd : p.d = Module.finrank 𝕜 E) :
    basisMean 𝕜 f ((p.z:ℝ) * profile 𝕜 x w f 0 +
      ((p.j : ℝ) * (∫ t, profile 𝕜 x w f t ∂Beta.law (p.a+1) ((D-1)*p.a)) +
       (p.r : ℝ) * (∫ t, profile 𝕜 x w f t ∂Beta.law p.a ((D-1)*p.a+1)))) := by
  have hj : 2 ≤ p.j := by
    unfold Plan.j
    rcases p.valid with ⟨hn,h⟩ | ⟨hn,h⟩ <;> rw [hn] <;> omega
  have hn : 0 < p.n := by have := p.valid; omega
  have ha : 0 < p.a := by unfold Plan.a; positivity
  have hsum : p.j + p.r + p.z = Module.finrank 𝕜 E := by have := p.slots.1; omega
  have hsize : p.j * (p.n+1) + p.r = Module.finrank 𝕜 E + p.n := by
    rw [← hd, Nat.add_comm _ p.r, Nat.mul_comm]
    exact Nat.mod_add_div (p.d+p.n) (p.n+1)
  have h := two_sizes hx hw ho hp hf hb ha (by omega) hsum hsize
  have hm : p.n * p.a = 1 := by unfold Plan.a; field_simp
  rw [hm] at h
  exact h

end Borel

theorem axis {n : ℕ} (hd : 2 ≤ Module.finrank 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1 / (n : ℝ)) : OrbitLaw.AxisLaw 𝕜 E n :=
  Dirichlet.axis hd hn

section Realization

open Quotient
variable {p : Plan}

/-- A single finite orbit accepts every strictly positive shape vector and zero padding.
The profile does not depend on the chosen shape vector. -/
theorem finite_dirichlet {d n z : ℕ} {ι : Type} [Fintype ι] {f : Vec 𝕜 d → ℝ}
    (o : OrbitLaw.FullOrbit f n) {x : Vec 𝕜 d} (hx : UnitVec x)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hc : 2 ≤ Fintype.card ι) (hd : z + Fintype.card ι = d) :
    Finite.basisAverage f ((z : ℝ) * o.h x 0 +
      ∑ i, ∫ t, o.h x t ∂Beta.law (s i) (Dirichlet.total s - s i)) := by
  classical
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  haveI := Dirichlet.probability hs
  let e : Fin z ⊕ ι ≃ Fin d := Fintype.equivOfCardEq (by simpa using hd)
  let S := {p : ι → ℝ | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}
  have ms : MeasurableSet S := by
    unfold S
    rw [Set.setOf_and,Set.setOf_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (Dirichlet.measurable_total (measurableSet_singleton 1))
  obtain ⟨p₀,h₀⟩ := (Dirichlet.support hs).exists
  let q := fun p => if p ∈ S then p else p₀
  have mq : Measurable q := Measurable.ite ms measurable_id measurable_const
  have hq (p) : (∀ i, 0 < q p i) ∧ ∑ i, q p i = 1 := by
    unfold q
    split
    next h => exact h
    next => exact h₀
  let r := fun p i => Dirichlet.pad z (q p) (e.symm i)
  have mr : Measurable r := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply _).comp ((Dirichlet.measurable_pad z).comp mq)
  have nr (p i) : 0 ≤ r p i := by
    unfold r
    cases e.symm i with
    | inl _ => exact le_rfl
    | inr j => exact ((hq p).1 j).le
  have sr (p) : ∑ i, r p i = 1 := by
    rw [← Equiv.sum_comp e (r p), Fintype.sum_sum_type]
    simp [r, Dirichlet.pad, (hq p).2]
  have h := o.simplex x hx (Dirichlet.law s) r mr nr sr
  rw [← Equiv.sum_comp e (fun i => ∫ a, o.h x (r a i) ∂Dirichlet.law s),
    Fintype.sum_sum_type] at h
  have he (i : ι) : (∫ a, o.h x (q a i) ∂Dirichlet.law s) =
      ∫ t, o.h x t ∂Beta.law (s i) (Dirichlet.total s - s i) := by
    rw [← Dirichlet.marginal_of_card hs hc i, integral_map
      (measurable_pi_apply i).aemeasurable (o.measurable x hx).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [Dirichlet.support hs] with a ha
    rw [show q a = a from if_pos (show a ∈ S from ha)]
  simpa [r, Dirichlet.pad, he] using h

theorem grouping (hn : GammaRatio.shape 𝕜 = p.a)
    {f : Vec 𝕜 p.d → ℝ} (hf : Finite.BorelRay f) : Nonempty (Finite.Grouping p f) :=
  OrbitLaw.finite_grouping p hn f hf

theorem quotient (𝕜 : Type*) [RCLike 𝕜] (p : Plan) (hn : GammaRatio.shape 𝕜 = p.a) :
    3/2 ≤ Finite.Cquot 𝕜 p.d ∧ Finite.Cquot 𝕜 p.d ≤ 1+p.L ∧ Finite.Cquot 𝕜 p.d ≤ 4 :=
  Finite.grouped_quotient 𝕜 p (fun _ hf => grouping hn hf)

/-- Real dimensions in the admissible range. -/
theorem real_quotient (p : Plan) (hn : p.n = 2) :
    3/2 ≤ Finite.Cquot ℝ p.d ∧ Finite.Cquot ℝ p.d ≤ 1+p.L ∧ Finite.Cquot ℝ p.d ≤ 4 :=
  quotient ℝ p (by rw [Plan.a, hn]; exact Dirichlet.real_shape)

/-- Complex dimensions in the admissible range. -/
theorem complex_quotient (p : Plan) (hn : p.n = 1) :
    3/2 ≤ Finite.Cquot ℂ p.d ∧ Finite.Cquot ℂ p.d ≤ 1+p.L ∧ Finite.Cquot ℂ p.d ≤ 4 :=
  quotient ℂ p (by rw [Plan.a, hn]; exact Dirichlet.complex_shape)

end Realization

end ProjectiveMomentLifting.GroupedBasis
