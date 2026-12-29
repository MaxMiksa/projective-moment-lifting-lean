import ProjectiveMomentLifting.TriplePeeling

namespace ProjectiveMomentLifting.Triple
open Finset
open scoped InnerProductSpace
variable {ι : Type*} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

set_option maxHeartbeats 1000000
theorem direction (s : Finset ι) (P : ι → V) (e : ι → ℝ)
    (hn : Module.finrank ℝ V < s.card) :
    ∃ q : ι → ℝ, (∑ i ∈ s, q i • P i) = 0 ∧ 0 ≤ ∑ i ∈ s, q i * e i ∧
      ∃ i ∈ s, q i ≠ 0 := by
  classical
  have h : ¬LinearIndependent ℝ (fun i : s => P i.val) := by
    intro li
    have h := li.fintype_card_le_finrank
    rw [Fintype.card_coe] at h
    exact not_le_of_gt hn h
  obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  let q := fun i => if h : i ∈ s then g ⟨i,h⟩ else 0
  have eq : ∑ i ∈ s, q i • P i = 0 := by
    rw [sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    simpa [q] using hg
  have ne : q j.val ≠ 0 := by simpa [q] using hj
  rcases le_total 0 (∑ i ∈ s, q i * e i) with le|le
  · exact ⟨q,eq,le,j.val,j.property,ne⟩
  exact ⟨fun i => -q i,by simp [neg_smul,eq],by simp [neg_mul,le],j.val,j.property,neg_ne_zero.mpr ne⟩

/-- Eliminate a linear dependence in the direction of nonincreasing
cost. The constant inner product with the mean preserves total mass. -/
theorem compress (P : ι → V) (M : V) (e : ι → ℝ) (B : ℝ)
    (hM : ∀ i, ⟪M,P i⟫_ℝ = 1/3)
    (base : ∀ (s : Finset ι) (w : ι → ℝ), s.card ≤ Module.finrank ℝ V →
      (∀ i ∈ s, 0 < w i) → ∑ i ∈ s, w i = 1 → ∑ i ∈ s, w i • P i = M →
      B ≤ ∑ i ∈ s, w i * e i)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hm : ∑ i ∈ s, w i = 1) (he : ∑ i ∈ s, w i • P i = M) :
    B ≤ ∑ i ∈ s, w i * e i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases le_or_gt s.card (Module.finrank ℝ V) with hn|hn
    · exact base s w hn hw hm he
    obtain ⟨q,hq,le,i,hi,ne⟩ := direction s P e hn
    have mq : ∑ i ∈ s, q i = 0 := by
      have h := congrArg (fun z => ⟪M,z⟫_ℝ) hq
      simp only [inner_sum,real_inner_smul_right,hM,← sum_mul,inner_zero_right] at h
      linarith
    let u := s.filter (fun x => 0 < q x)
    have un : u.Nonempty := by
      apply Classical.byContradiction
      intro bad
      have np (x) (hx : x ∈ s) : q x ≤ 0 :=
        le_of_not_gt fun h => bad ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
      exact ne ((sum_eq_zero_iff_of_nonpos np).mp mq i hi)
    obtain ⟨a,ha,lo⟩ := exists_min_image u (fun x => w x / q x) un
    obtain ⟨as',ap⟩ := mem_filter.mp ha
    let r := w a / q a
    have rp : 0 < r := div_pos (hw _ as') ap
    let v := fun x => w x - r*q x
    have vp (x) (hx : x ∈ s) : 0 ≤ v x := by
      apply sub_nonneg.mpr
      rcases le_or_gt (q x) 0 with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos rp.le h).trans (hw x hx).le
      exact (le_div_iff₀ h).mp (lo x (mem_filter.mpr ⟨hx,h⟩))
    let t := s.filter (fun x => 0 < v x)
    have sub : t ⊆ s := filter_subset _ _
    have strict : t ⊂ s := ⟨sub,fun h => by
      have l := (mem_filter.mp (h as')).2
      simp [v,r,ap.ne'] at l⟩
    have zero (x) (hx : x ∈ s) (h : x ∉ t) : v x = 0 :=
      (vp x hx).antisymm' (le_of_not_gt fun h' => h (mem_filter.mpr ⟨hx,h'⟩))
    have vm : ∑ x ∈ t, v x = 1 := by
      rw [sum_subset sub zero]
      simp only [v,sum_sub_distrib,← mul_sum,hm,mq,mul_zero,sub_zero]
    have ve : ∑ x ∈ t, v x • P x = M := by
      rw [sum_subset sub (fun x hx h => by rw [zero x hx h,zero_smul])]
      simp only [v,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,he,hq,smul_zero,sub_zero]
    apply (ih t strict v (fun x hx => (mem_filter.mp hx).2) vm ve).trans
    rw [sum_subset sub (fun x hx h => by rw [zero x hx h,zero_mul])]
    simp only [v,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    exact sub_le_self _ (mul_nonneg rp.le le)

end ProjectiveMomentLifting.Triple
