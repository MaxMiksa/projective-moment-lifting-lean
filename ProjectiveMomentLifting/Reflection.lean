import ProjectiveMomentLifting.Exceptional
import ProjectiveMomentLifting.Intervals

/-! A direct proof for the real three-dimensional endpoint. Subtracting
two tests at the same latitude eliminates the reflected coordinate
before integration. -/
noncomputable section
namespace ProjectiveMomentLifting.Reflection
open MeasureTheory Set Latitude Exceptional Quotient Finite

variable {h : ℝ → ℝ} {C b r : ℝ}

theorem symmetrize (hm : Measurable h) (hc : ∀ x, |h x| ≤ C)
    {s a : ℝ} (hs : 0 < s)
    (ht : ∀ t ∈ Icc (0:ℝ) s, |h t + h (s-t) + a| ≤ r) :
    |2/s * (∫ t in (0:ℝ)..s, h t) + a| ≤ r := by
  have hi {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) :
      IntervalIntegrable f volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le]
    exact (integrable_const C).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => hb t)
  have h₁ := hi hm hc
  have h₂ := hi (f := fun t => h (s-t)) (by fun_prop) (fun t => hc _)
  have hl := intervalIntegral.integral_mono_on hs.le (intervalIntegrable_const (a := 0)
    (b := s) (μ := volume) (c := -r-a)) (h₁.add h₂)
    (fun t ht' => by linarith [(abs_le.mp (ht t ht')).1])
  have hu := intervalIntegral.integral_mono_on hs.le (h₁.add h₂)
    (intervalIntegrable_const (a := 0) (b := s) (μ := volume) (c := r-a))
    (fun t ht' => by linarith [(abs_le.mp (ht t ht')).2])
  simp only [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_comp_sub_left h,sub_self,sub_zero] at hl hu
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hs <;> field_simp <;> nlinarith

def test (h : ℝ → ℝ) (b r : ℝ) :=
  ∀ l : List ℝ, l.length ≤ 3 → (∀ y ∈ l, 0 ≤ y) → l.sum = 1 →
    |(l.map h).sum + ((3:ℝ)-l.length)*h 0 - b| ≤ r

theorem compare (hm : Measurable h) (hc : ∀ x, |h x| ≤ C) (ht : test h b r)
    (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    |h 0 + h s - 2/s * (∫ t in (0:ℝ)..s, h t)| ≤ 2*r := by
  have hp := ht [s,1-s] (by norm_num) (by simp [hs.1.le,hs.2.le]) (by simp)
  norm_num at hp
  have hq := symmetrize hm hc (a := h (1-s)-b) (r := r) hs.1 (by
    intro t h'
    have h₃ := ht [t,s-t,1-s] (by norm_num) (by simp [h'.1,h'.2,hs.2.le]) (by simp)
    norm_num at h₃
    convert h₃ using 2
    ring)
  rw [abs_le] at hp hq ⊢
  constructor <;> linarith

theorem combine (hm : Measurable h) (hc : ∀ x, |h x| ≤ C) (ht : test h b r) :
    |2*h 0 + pairPart h - tailPart h - b| ≤ 3*r := by
  have hp := symmetrize hm hc (a := h 0-b) (r := r) zero_lt_one (by
    intro t h'
    have h₂ := ht [t,1-t] (by norm_num) (by simp [h'.1,h'.2]) (by simp)
    norm_num at h₂
    convert h₂ using 2
    ring)
  rw [div_one] at hp
  have hw : IntervalIntegrable weight volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact Tail.weight_integrable
  have hi : IntervalIntegrable h volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (integrable_const C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => hc t)
  have hj : IntervalIntegrable (fun t => weight t * h t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    simpa only [mul_comm] using Tail.weight_integrable.bdd_mul hm.aestronglyMeasurable
      ⟨C, fun t => hc t⟩
  have hk := (Tail.tail_integrable hm (fun t _ => hc t)).1
  have hu : pairPart h = 2 * (∫ t in (0:ℝ)..1, h t) +
      ∫ t in (0:ℝ)..1, weight t * h t := by
    simp only [pairPart,add_mul,intervalIntegral.integral_add (hi.const_mul 2) hj,
      intervalIntegral.integral_const_mul]
  let f := fun s => weight s*h 0 + weight s*h s - weight s*(2/s * ∫ t in (0:ℝ)..s, h t)
  have hf : IntervalIntegrable f volume 0 1 := ((hw.mul_const _).add hj).sub hk
  have he : (∫ s in (0:ℝ)..1, f s) = h 0 +
      (∫ s in (0:ℝ)..1, weight s*h s) - tailPart h := by
    unfold f tailPart
    rw [intervalIntegral.integral_sub ((hw.mul_const _).add hj) hk,
      intervalIntegral.integral_add (hw.mul_const _) hj, intervalIntegral.integral_mul_const,
      weight_mass,one_mul]
  have hle : |∫ s in (0:ℝ)..1, f s| ≤ 2*r := by
    conv_rhs => rw [← one_mul (2*r),← weight_mass,← intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      zero_le_one).mp (hw.mul_const _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hpos : 0 ≤ weight s := by have := hs.1; unfold weight; positivity
    rw [Real.norm_eq_abs,show f s = weight s * (h 0 + h s - 2/s *
      (∫ t in (0:ℝ)..s, h t)) by unfold f; ring,abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (compare hm hc ht s hs) hpos
  rw [he] at hle
  rw [hu,abs_le]
  rw [abs_le] at hp hle
  constructor <;> linarith

theorem fit {f : Vec ℝ 3 → ℝ} (hf : BorelRay f) (hr : r ∈ Radii f) :
    4*r ∈ Errors f := by
  obtain ⟨o⟩ := OrbitLaw.finite_orbit (by decide : 2 ≤ 3) Dirichlet.real_shape f hf
  obtain ⟨c,hc⟩ := hr
  obtain ⟨M,hM⟩ := o.bounded_all
  refine ⟨affine o.A (15/2) (-(3/2)*o.m),hermitian_affine o.matrix _ _,?_⟩
  intro x hx
  have h := combine (b := c) (r := r) (o.measurable x hx) (hM x)
    (fun l hl hn hs => by simpa using (o.list_average hx l hl hn hs).bound hc)
  have ht := o.moment x hx
  have hm := o.mean x hx
  have ha := (o.axis x hx).bound hc
  push_cast at ht hm ha
  have e := difference (o.measurable x hx) (fun t _ => hM x t)
  rw [ht,hm] at e
  rw [eval_affine _ _ _ hx]
  rw [abs_le] at ha h ⊢
  constructor <;> linarith

theorem real_three : 13/6 ≤ Cquot ℝ 3 ∧ Cquot ℝ 3 ≤ 4 := by
  have h := ratio_bounds (K := ℝ) (by decide : 3 ≤ 3) (by norm_num : (0:ℝ)<4)
    (fun _ hf _ hr => fit hf hr)
  exact ⟨le_csSup (Intervals.bounded h.1) (TrineBounds.ratio_three ℝ), h.2⟩

end ProjectiveMomentLifting.Reflection
