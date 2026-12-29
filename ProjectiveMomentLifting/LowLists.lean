import ProjectiveMomentLifting.ListLaws

/-! Two ordered three-coordinate laws. The common beta marginal cancels
in the difference of their counting measures. -/
noncomputable section
namespace ProjectiveMomentLifting.LowLists
open MeasureTheory

variable {n z : ℕ} [NeZero n]

private def ordered (e : Fin 3 ≃ Fin z ⊕ Fin n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) : ListLaws.Law 3 where
  μ := (Dirichlet.padded z w).map (fun q => q ∘ e)
  prob := by
    haveI := Dirichlet.padded_probability hw z
    exact isProbabilityMeasure_map (measurable_pi_lambda _ fun _ => measurable_pi_apply _).aemeasurable
  support := by
    have hm : Measurable (fun q : Fin z ⊕ Fin n → ℝ => q ∘ e) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    apply (ae_map_iff hm.aemeasurable ?_).mpr
    · filter_upwards [Dirichlet.padded_support hw z] with q hq
      refine ⟨fun i => ?_,(e.sum_comp q).trans hq.2.2⟩
      change 0 ≤ q (e i)
      cases e i with
      | inl j => exact (hq.1 j).ge
      | inr j => exact (hq.2.1 j).le
    · simp only [Set.setOf_and,Set.setOf_forall]
      exact (MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (measurable_pi_apply i)).inter
          ((Dirichlet.measurable_total (ι := Fin 3)) (measurableSet_singleton 1))

private theorem ordered_mean (e : Fin 3 ≃ Fin z ⊕ Fin n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hn : 2 ≤ n) {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ t, |h t| ≤ C) :
    (∫ q, ∑ j, h (q j) ∂(ordered e w hw).μ) =
      z * h 0 + ∑ i, ∫ t, h t ∂Beta.law (w i) (Dirichlet.total w - w i) := by
  have hf : Measurable (fun q : Fin 3 → ℝ => ∑ j, h (q j)) :=
    Finset.measurable_sum _ fun j _ => hm.comp (measurable_pi_apply j)
  have he : Measurable (fun q : Fin z ⊕ Fin n → ℝ => q ∘ e) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rw [ordered,integral_map he.aemeasurable hf.aestronglyMeasurable,
    ← Dirichlet.counting hw (by simpa using hn) z hm (C := C) (fun t _ => hb t)]
  apply integral_congr_ae
  filter_upwards with q
  exact e.sum_comp (fun i => h (q i))

/-- The two positive coordinates have shapes three halves and one.
The last coordinate is identically zero. -/
def pair : ListLaws.Law 3 :=
  ordered ((finSumFinEquiv (m := 2) (n := 1)).symm.trans (Equiv.sumComm _ _))
    ![3/2,1] (by intro i; fin_cases i <;> norm_num)

/-- The three positive coordinates have shapes one half, one, and one. -/
def tail : ListLaws.Law 3 :=
  ordered ((finSumFinEquiv (m := 3) (n := 0)).symm.trans (Equiv.sumComm _ _))
    ![1/2,1,1] (by intro i; fin_cases i <;> norm_num)

theorem pair_mean {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ t, |h t| ≤ C) :
    (∫ q, ∑ j, h (q j) ∂pair.μ) = h 0 +
      ((∫ t, h t ∂Beta.law (3/2) 1) + (∫ t, h t ∂Beta.law 1 (3/2))) := by
  rw [pair,ordered_mean _ _ _ (by decide) hm hb]
  norm_num [Dirichlet.total,Fin.sum_univ_two]

theorem tail_mean {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ t, |h t| ≤ C) :
    (∫ q, ∑ j, h (q j) ∂tail.μ) =
      (∫ t, h t ∂Beta.law (1/2) 2) + 2*(∫ t, h t ∂Beta.law 1 (3/2)) := by
  rw [tail,ordered_mean _ _ _ (by decide) hm hb]
  have he : (![1/2,1,1] : Fin 3 → ℝ) 2 = 1 := rfl
  simp only [Dirichlet.total,Fin.sum_univ_three,he]
  norm_num
  ring

theorem difference {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ t, |h t| ≤ C) :
    2*(∫ q, ∑ j, h (q j) ∂pair.μ) - (∫ q, ∑ j, h (q j) ∂tail.μ) =
      2*h 0 + 15/2*(∫ t, t*h t ∂Beta.base 3 (1/2)) -
        3/2*(∫ t, h t ∂Beta.base 3 (1/2)) := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hi : Integrable h (Beta.law (1/2) 1) :=
    Beta.bounded_integrable ha zero_lt_one hm (C := C) (fun t _ => hb t)
  have ht : Integrable (fun t => t*h t) (Beta.law (1/2) 1) := by
    apply Beta.bounded_integrable ha zero_lt_one (measurable_id.mul hm) (C := C)
    intro t h'
    rw [id_eq,abs_mul,abs_of_pos h'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h'.2.le).trans (hb t)
  have left := Beta.tilt_left ha zero_lt_one h
  have right := Beta.tilt_right ha zero_lt_one h
  rw [show (1/2:ℝ)+1 = 3/2 by norm_num] at left
  rw [show (1:ℝ)+1 = 2 by norm_num] at right
  simp_rw [sub_mul,one_mul] at right
  rw [integral_sub hi ht] at right
  rw [pair_mean hm hb,tail_mean hm hb,left,right,Beta.base,
    show (3-1)*(1/2:ℝ) = 1 by norm_num]
  ring

end ProjectiveMomentLifting.LowLists
