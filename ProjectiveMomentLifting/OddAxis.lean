import ProjectiveMomentLifting.OddProfile

/-!
# Restoring the affine part

The mean of each Beta law determines the correction to the
adjusted test. Balance removes the zero value and leaves the
distinguished axis value with coefficient one after scaling.
-/

noncomputable section
namespace ProjectiveMomentLifting.Odd
open MeasureTheory Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem avg_adjust (p : Slot) {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (hc : ∀ t, |f t| ≤ C) (v : ℝ) :
    avg p (adjust f v) = avg p f - f 0 - (v-f 0)*(a p/(a p+b p)) := by
  haveI := Beta.probability (ap p) (bp p)
  have h := Beta.bounded_integrable (ap p) (bp p) hm (fun t _ => hc t)
  have k := Beta.bounded_integrable (ap p) (bp p) (f := fun t => t) measurable_id
    (C := 1) (fun t ht => by rw [abs_of_pos ht.1]; exact ht.2.le)
  have e : adjust f v =ᵐ[Beta.law (a p) (b p)] fun t => f t - f 0 - (v-f 0)*t := by
    filter_upwards [Beta.support (a p) (b p)] with t ht
    exact adjust_eq f v ⟨ht.1.le,ht.2.le⟩
  unfold avg
  rw [integral_congr_ae e,integral_sub (show Integrable (fun t => f t-f 0) _ from
    h.sub (integrable_const _)) (k.const_mul _),integral_sub h (integrable_const _),
    integral_const_mul,Beta.mean (ap p) (bp p)]
  simp [Measure.real]

theorem scale_identity (D W A M X Y v z c : ℝ) (hd : 0 < D)
    (ha : A = D*(3*W/2-M)) :
    (D+2)*W/2*(D*X-z-(v-z)*(3/(D+2))) - A*(Y-z-(v-z)*(1/D)) -
      (M-W)*(c-v-(D-1)*z) =
    -(W*v-W*D*(D/2+1)*X+A*Y+(M-W)*c) := by
  rw [ha]
  field_simp
  ring

theorem axis {d A U : ℕ} {P N : Rows} (cert : Certificate d A U P N)
    (hd : d = 5 ∨ d = 7) {f : ℝ → ℝ} (hm : Measurable f) {C B c v : ℝ}
    (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - c| ≤ B)
    (haxis : |v + ((d:ℝ)-1)*f 0 - c| ≤ B) :
    |v - d*((d:ℝ)/2+1)*(∫ t, t*f t ∂Beta.base d (1/2)) +
      (A:ℝ)/unit*(∫ t, f t ∂Beta.base d (1/2)) + (net P N-unit)/unit*c| ≤
      (U:ℝ)/unit*B := by
  have h0 : |c-v-((d:ℝ)-1)*f 0| ≤ B := by
    rw [abs_le] at haxis ⊢
    constructor <;> linarith
  have h := adjusted_test v hs
  have u := centered cert (adjust_meas hm v) (uniform (by omega) hc h h0) h h0
  have hd' : (1:ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have bl : b (baseSlot d) = ((d:ℝ)-1)*(1/2) := by
    rcases hd with rfl|rfl <;> norm_num [b,baseSlot]
  have bh : b (highSlot d) = ((d:ℝ)-1)*(1/2) := by
    rcases hd with rfl|rfl <;> norm_num [b,highSlot]
  have al : a (baseSlot d) = 1/2 := by norm_num [a,baseSlot]
  have ah : a (highSlot d) = 1/2+1 := by norm_num [a,highSlot]
  have l : avg (baseSlot d) f = ∫ t, f t ∂Beta.base d (1/2) := by
    unfold avg Beta.base
    rw [al,bl]
  have k : avg (highSlot d) f = d*(∫ t, t*f t ∂Beta.base d (1/2)) := by
    unfold avg
    rw [ah,bh,Beta.large_group hd' (by norm_num)]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  have r : a (highSlot d)/(a (highSlot d)+b (highSlot d)) = 3/((d:ℝ)+2) := by
    rw [ah,bh,show (1:ℝ)/2+1+((d:ℝ)-1)*(1/2) = (d+2)/2 by ring]
    field_simp
    ring
  have s : a (baseSlot d)/(a (baseSlot d)+b (baseSlot d)) = 1/(d:ℝ) := by
    rw [al,bl,show (1:ℝ)/2+((d:ℝ)-1)*(1/2) = d/2 by ring]
    ring
  have z : (A:ℝ) + d*mass P = d*(15000000000000+(mass N:ℝ)) := by
    exact_mod_cast cert.balance
  have aeq : (A:ℝ) = d*(3*(unit:ℝ)/2-net P N) := by
    unfold net unit
    push_cast
    linarith
  have teq : (target d:ℝ) = ((d:ℝ)+2)*unit/2 := by
    unfold target unit
    push_cast
    ring
  rw [avg_adjust _ hm hc,avg_adjust _ hm hc,k,l,r,s,teq,
    scale_identity _ _ _ _ _ _ _ _ _ (by linarith) aeq,abs_neg] at u
  have wp : (0:ℝ) < unit := by norm_num [unit]
  apply le_of_mul_le_mul_left _ wp
  rw [← abs_of_pos wp,← abs_mul,abs_of_pos wp]
  convert u using 1
  · congr 1
    field_simp
    ring
  · field_simp

end ProjectiveMomentLifting.Odd
