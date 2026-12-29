import ProjectiveMomentLifting.MovingPrice

/-! Vanishing of bounded-overlap perturbations against arbitrary bounded
functionals. No sequential continuity of these functionals is needed. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Filter Topology
variable {Y : Type*} [MeasurableSpace Y]

def ωf : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev along : Filter ℕ := ωf
theorem along_le : along ≤ atTop := Ultrafilter.of_le _

theorem converge {f : ℕ → ℝ} {M : ℝ} (h : ∀ n, |f n| ≤ M) :
    Tendsto f along (𝓝 (limUnder along f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (ωf.map f)
    (le_principal_iff.mpr (show Set.Icc (-M) M ∈ map f along from
      mem_map.mpr (mem_of_superset univ_mem fun n _ => abs_le.mp (h n))))
  exact ⟨x,hx⟩

theorem vanish {f : ℕ → ℝ} {C : ℝ} (h : ∀ s : Finset ℕ, ∑ i ∈ s, f i ≤ C) :
    ∀ ε > 0, ∀ᶠ i in along, f i < ε := by
  intro ε he
  by_contra bad
  have hf : ∀ᶠ i in along, ¬ f i < ε :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp bad)
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  rw [div_lt_iff₀ he] at hn
  have hs : ∀ k : ℕ, ∃ s : Finset ℕ, s.card = k ∧ ∀ i ∈ s, ε ≤ f i := by
    intro k
    induction k with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨s,hs,ht⟩ := ih
      obtain ⟨i,hi,hm⟩ := (hf.and ((eventually_gt_atTop (s.sup id)).filter_mono along_le)).exists
      have hn : i ∉ s := fun h => not_le_of_gt hm (Finset.le_sup (f := id) h)
      exact ⟨insert i s,by simp [hn,hs],by simpa [ht] using
        (show (ε ≤ f i) ∧ ∀ j ∈ s, ε ≤ f j from ⟨le_of_not_gt hi,ht⟩)⟩
  obtain ⟨s,hs,ht⟩ := hs n
  apply not_le_of_gt hn
  simpa [hs] using (Finset.sum_le_sum ht).trans (h s)

theorem disappears (J : Dual (F Y)) (f : ℕ → F Y)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ (s : Finset ℕ) (y : Y), ∑ i ∈ s, |value (f i) y| ≤ C) :
    Tendsto (fun i => J (f i)) along (𝓝 0) := by
  have hu (s : Finset ℕ) : |∑ i ∈ s, J (f i)| ≤ ‖J‖*C := by
    have hn : ‖∑ i ∈ s, f i‖ ≤ C := by
      apply uniform_bound _ hc
      intro y
      change ‖(tests Y).eval y _‖ ≤ C
      rw [map_sum,Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (h s y)
    rw [← map_sum,← Real.norm_eq_abs]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := vanish (f := fun i => J (f i)) (fun s => (le_abs_self _).trans (hu s)) ε he
  have hm := vanish (f := fun i => -J (f i)) (C := ‖J‖*C)
    (fun s => by rw [Finset.sum_neg_distrib]; exact (neg_le_abs _).trans (hu s)) ε he
  filter_upwards [hp,hm] with i hi hj
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith,hi⟩

def off (s : Set Y) (hs : MeasurableSet s) : F Y →ₗ[ℝ] F Y where
  toFun f := pack (sᶜ.indicator (value f)) ((measurable_value f).indicator hs.compl)
    ‖f‖ (fun y => by
      by_cases hy : y ∈ s
      · simp [hy]
      · simpa only [Set.indicator_of_mem (Set.mem_compl hy)] using value_bound f y)
  map_add' f g := Borel.ext fun y => by
    change sᶜ.indicator (value (f+g)) y = sᶜ.indicator (value f) y + sᶜ.indicator (value g) y
    by_cases hy : y ∈ s <;> simp [hy] <;> rfl
  map_smul' a f := Borel.ext fun y => by
    change sᶜ.indicator (value (a • f)) y = a * sᶜ.indicator (value f) y
    by_cases hy : y ∈ s <;> simp [hy] <;> rfl

theorem off_apply (s : Set Y) (hs : MeasurableSet s) (f : F Y) (y : Y) :
    value (off s hs f) y = sᶜ.indicator (value f) y := rfl

theorem off_bound (s : Set Y) (hs : MeasurableSet s) (f : F Y) : ‖off s hs f‖ ≤ ‖f‖ := by
  apply uniform_bound _ (norm_nonneg _)
  intro y
  rw [off_apply]
  by_cases hy : y ∈ s
  · simp [hy]
  · simpa only [Set.indicator_of_mem (Set.mem_compl hy)] using value_bound f y

end ProjectiveMomentLifting.Moving
