import ProjectiveMomentLifting.SpectralExpansion

noncomputable section
open Real Set MeasureTheory
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1200000

variable {P Q R : Form} {f : Func}

/-- Squared length of the orthogonal projection onto the closure of the mode,
expressed variationally without selecting a representative of the projection. -/
def modalEnergy (P Q : Form) (f : Func) (n : ℕ) : ℝ :=
  sSup ((fun v => 2 * P f v - P v v) '' (mode P Q f n : Set Func))

theorem energyNonempty (P Q : Form) (f : Func) (n : ℕ) :
    ((fun v => 2 * P f v - P v v) '' (mode P Q f n : Set Func)).Nonempty :=
  ⟨_,0,Submodule.zero_mem _,rfl⟩

theorem energyBounded (hp : ∀ a b, P a b = P b a) (hn : ∀ a, 0 ≤ P a a)
    (Q : Form) (f : Func) (n : ℕ) :
    BddAbove ((fun v => 2 * P f v - P v v) '' (mode P Q f n : Set Func)) := by
  refine ⟨P f f,?_⟩
  rintro _ ⟨v,_,rfl⟩
  have h := hn (f-v)
  simp only [map_sub,LinearMap.sub_apply,hp v f] at h
  dsimp only
  linarith

theorem leEnergy (hp : ∀ a b, P a b = P b a) (hn : ∀ a, 0 ≤ P a a)
    {v : Func} {n : ℕ} (hv : v ∈ mode P Q f n) :
    2 * P f v - P v v ≤ modalEnergy P Q f n :=
  le_csSup (energyBounded hp hn Q f n) ⟨v,hv,rfl⟩

theorem energyNonneg (hp : ∀ a b, P a b = P b a) (hn : ∀ a, 0 ≤ P a a)
    (Q : Form) (f : Func) (n : ℕ) : 0 ≤ modalEnergy P Q f n := by
  simpa using leEnergy hp hn (Submodule.zero_mem (mode P Q f n))

theorem energyLow (hp : ∀ a b, P a b = P b a) (hn : ∀ a, 0 ≤ P a a)
    (Q : Form) (f : Func) {n : ℕ} (h : n < 3) : modalEnergy P Q f n = 0 := by
  refine le_antisymm (csSup_le (energyNonempty _ _ _ _) ?_) (energyNonneg hp hn _ _ _)
  rintro _ ⟨v,hv,rfl⟩
  change v ∈ mode P Q f n at hv
  dsimp only
  rw [hv.2 h]
  linarith [hn v]

theorem orthModes (hp : ∀ a b, P a b = P b a) (hq : ∀ a b, Q a b = Q b a)
    {i j : ℕ} {v w : Func} (hv : v ∈ mode P Q f i) (hw : w ∈ mode P Q f j)
    (hne : i ≠ j) : P v w = 0 := by
  have h : legendre i ≠ legendre j := by
    rcases lt_or_gt_of_ne hne with e|e
    · exact distinctLegendre e
    · exact (distinctLegendre e).symm
  have e := hq v w
  rw [hw.1.1 v,hv.1.1 w,hp w v] at e
  exact (mul_eq_zero.mp (show (legendre i-legendre j)*P v w = 0 by rw [sub_mul,e,sub_self])).resolve_left
    (sub_ne_zero.mpr h)

theorem residualEnergy (hp : ∀ a b, P a b = P b a) (hq : ∀ a b, Q a b = Q b a)
    (hr : ∀ a b, R a b = R b a) {r : ℕ → ℝ}
    (he : ∀ i, ∀ v ∈ mode P Q f i, ∀ h, R h v = r i * P h v)
    {u : ℕ → Func} (hu : ∀ i, u i ∈ mode P Q f i) (s : Finset ℕ) :
    R (f - ∑ i ∈ s, u i) (f - ∑ i ∈ s, u i) =
      R f f - ∑ i ∈ s, r i * (2 * P f (u i) - P (u i) (u i)) := by
  let g := ∑ i ∈ s, u i
  have diag (i : ℕ) (hi : i ∈ s) : P g (u i) = P (u i) (u i) := by
    unfold g
    rw [map_sum,LinearMap.sum_apply]
    exact Finset.sum_eq_single_of_mem i hi (fun j _ hj =>
      orthModes hp hq (hu j) (hu i) hj)
  have k : 2*R f g - R g g = ∑ i ∈ s, r i * (2 * P f (u i) - P (u i) (u i)) := by
    change 2 * R f (∑ i ∈ s, u i) - R g (∑ i ∈ s, u i) = _
    rw [map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he _ _ (hu i),he _ _ (hu i),diag i hi]
    ring
  change R (f-g) (f-g) = _
  simp only [map_sub,LinearMap.sub_apply,hr g f]
  linarith

theorem supremumSum {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (s : Finset ℕ)
    {B : ℝ} (hb : ∀ u : ℕ → Func, (∀ i, u i ∈ mode P Q f i) →
      (∑ i ∈ s, r i * (2 * P f (u i) - P (u i) (u i))) ≤ B) :
    (∑ i ∈ s, r i * modalEnergy P Q f i) ≤ B := by
  induction s using Finset.induction_on generalizing B with
  | empty => exact hb (fun _ => 0) (fun _ => Submodule.zero_mem _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← le_sub_iff_add_le]
    have h (v : Func) (hv : v ∈ mode P Q f i) :
        r i * (2*P f v - P v v) ≤ B - ∑ j ∈ s, r j * modalEnergy P Q f j := by
      rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
      apply ih
      intro u hu
      let w (j : ℕ) := if j = i then v else u j
      have hw (j) : w j ∈ mode P Q f j := by
        unfold w
        split
        next e => subst j; exact hv
        next => exact hu j
      have k := hb w hw
      rw [Finset.sum_insert hi,show w i = v by simp [w]] at k
      have eq : (∑ j ∈ s, r j*(2*P f (w j)-P (w j) (w j))) =
          ∑ j ∈ s, r j*(2*P f (u j)-P (u j) (u j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [w,show j ≠ i by rintro rfl; contradiction]
      rw [eq] at k
      linarith
    rcases (hr i).eq_or_lt with e|e
    · simpa only [← e,zero_mul] using h 0 (Submodule.zero_mem _)
    rw [mul_comm,← le_div_iff₀ e]
    apply csSup_le (energyNonempty _ _ _ _)
    rintro _ ⟨v,hv,rfl⟩
    rw [le_div_iff₀ e,mul_comm]
    exact h v hv

end ProjectiveMomentLifting.JointBound
