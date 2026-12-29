import ProjectiveMomentLifting.Dirichlet
import ProjectiveMomentLifting.Grouped

/-! Moment lists on a fixed, ordered index type. -/
noncomputable section
namespace ProjectiveMomentLifting.ListLaws
open MeasureTheory Grouped

structure Law (d : ℕ) where
  μ : Measure (Fin d → ℝ)
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ t ∂μ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1

attribute [instance] Law.prob

variable {d : ℕ}

def first (i : Fin d) : Law d where
  μ := Measure.dirac (fun j => if j = i then 1 else 0)
  prob := inferInstance
  support := by
    apply (ae_dirac_iff ?_).mpr
    rotate_left
    · simp only [Set.setOf_and,Set.setOf_forall]
      exact (MeasurableSet.iInter fun j =>
        measurableSet_le measurable_const (measurable_pi_apply j)).inter
          ((Dirichlet.measurable_total (ι := Fin d)) (measurableSet_singleton 1))
    simp
    intro j
    split <;> norm_num

theorem first_mean (i : Fin d) (h : ℝ → ℝ) :
    (∫ q, ∑ j, h (q j) ∂(first i).μ) = h 1 + ((d:ℝ)-1)*h 0 := by
  rw [first,integral_dirac]
  have he (j : Fin d) :
      h (if j = i then 1 else 0) = (if j = i then h 1-h 0 else 0) + h 0 := by
    split <;> ring
  simp_rw [he,Finset.sum_add_distrib]
  simp
  ring

variable {k r z m : ℕ} {α : ℝ}

abbrev Idx (z k r : ℕ) := Fin z ⊕ Fin k ⊕ Fin r

def index (hs : z+k+r = d) : Fin d ≃ Idx z k r :=
  Fintype.equivOfCardEq (by simp [← Nat.add_assoc,hs])

theorem reindex_measurable (hs : z+k+r = d) :
    Measurable (fun q : Idx z k r → ℝ => q ∘ index hs) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def blocks (hs : z+k+r = d) (hc : 2 ≤ k+r) (m : ℕ) (ha : 0 < α) : Law d where
  μ := (Dirichlet.padded z (Dirichlet.shapes k r m α)).map (fun q => q ∘ index hs)
  prob := by
    haveI := Dirichlet.padded_probability (Dirichlet.shapes_pos (k := k) (r := r)
      (m := m) ha) z
    exact isProbabilityMeasure_map (reindex_measurable hs).aemeasurable
  support := by
    haveI : Nonempty (Fin k ⊕ Fin r) :=
      Fintype.card_pos_iff.mp (by simp;omega)
    apply (ae_map_iff (reindex_measurable hs).aemeasurable ?_).mpr
    · filter_upwards [Dirichlet.padded_support (Dirichlet.shapes_pos (k := k)
        (r := r) (m := m) ha) z] with q hq
      refine ⟨fun i => ?_, ((index hs).sum_comp q).trans hq.2.2⟩
      change 0 ≤ q (index hs i)
      cases index hs i with
      | inl j => exact (hq.1 j).ge
      | inr j => exact (hq.2.1 j).le
    · simp only [Set.setOf_and,Set.setOf_forall]
      exact (MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (measurable_pi_apply i)).inter
          ((Dirichlet.measurable_total (ι := Fin d)) (measurableSet_singleton 1))

theorem block_mean (hs : z+k+r = d) (hc : 2 ≤ k+r) (ha : 0 < α)
    (h : k * (m+1) + r = d + m) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, |f t| ≤ C) :
    (∫ q, ∑ i, f (q i) ∂(blocks hs hc m ha).μ) =
      z * f 0 + (k * (∫ t, f t ∂Beta.law (α + m*α) ((d-1 : ℝ)*α)) +
        r * (∫ t, f t ∂Beta.law α ((d-1 : ℝ)*α + m*α))) := by
  have hm : Measurable (fun q : Fin d → ℝ => ∑ i, f (q i)) :=
    Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [blocks,integral_map (reindex_measurable hs).aemeasurable hm.aestronglyMeasurable,
    ← Dirichlet.two_sizes ha h hc z hf hb]
  apply integral_congr_ae
  filter_upwards with q
  exact (index hs).sum_comp (fun i => f (q i))

theorem enough (p : Plan) : 2 ≤ p.j+p.r := by
  unfold Plan.j Plan.r
  rcases p.valid with ⟨h,d⟩|⟨h,d⟩ <;> rw [h] <;> omega

theorem positive (p : Plan) : 0 < p.a := by
  have : 0 < p.n := by have := p.valid; omega
  unfold Plan.a
  positivity

def groups (p : Plan) := blocks p.slots.1 (enough p) p.n (positive p)

theorem groups_mean (p : Plan) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, |f t| ≤ C) :
    (∫ q, ∑ i, f (q i) ∂(groups p).μ) =
      p.z * f 0 + (p.j * (∫ t, f t ∂Beta.law (p.a+1) (((p.d:ℝ)-1)*p.a)) +
        p.r * (∫ t, f t ∂Beta.law p.a (((p.d:ℝ)-1)*p.a+1))) := by
  have he : p.j*(p.n+1)+p.r = p.d+p.n := by
    rw [mul_comm,add_comm]
    exact Nat.mod_add_div _ _
  have hn : (p.n:ℝ)*p.a = 1 := by
    have hh : (p.n:ℝ) ≠ 0 := by exact_mod_cast (show p.n ≠ 0 by have := p.valid;omega)
    simp [Plan.a,hh]
  rw [groups,block_mean _ _ _ he hf hb,hn]

end ProjectiveMomentLifting.ListLaws
