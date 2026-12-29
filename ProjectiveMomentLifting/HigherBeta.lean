import ProjectiveMomentLifting.HighOrder
import ProjectiveMomentLifting.Beta

/-! Normalization of power tilts and cancellation of the equatorial mass. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherBeta
open MeasureTheory HighOrder

theorem power_tilt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    0 < (∫ t, t^i ∂Beta.law a b) ∧
    ∀ F : ℝ → ℝ, (∫ t, F t ∂Beta.law (a+i) b) =
      (∫ t, t^i * F t ∂Beta.law a b) / (∫ t, t^i ∂Beta.law a b) := by
  induction i with
  | zero =>
    simp only [pow_zero, Beta.mass ha hb, Nat.cast_zero, add_zero, one_mul, div_one]
    exact ⟨zero_lt_one, fun _ => trivial⟩
  | succ i ih =>
    have h : 0 < a+i := by positivity
    have e := ih.2 id
    simp only [id_eq, ← pow_succ, Beta.mean h hb] at e
    have he := (div_eq_div_iff (by positivity : a+i+b ≠ 0) ih.1.ne').mp e
    have hpos : 0 < (∫ t, t^(i+1) ∂Beta.law a b) :=
      pos_of_mul_pos_left (he ▸ mul_pos h ih.1 : 0 < (∫ t, t^(i+1) ∂Beta.law a b)*(a+i+b))
        (by positivity)
    refine ⟨hpos, fun F => ?_⟩
    rw [Nat.cast_succ, ← add_assoc, Beta.tilt_left h hb, ih.2 (fun t => t * F t)]
    simp_rw [← mul_assoc, ← pow_succ]
    have hp := ih.1
    field_simp
    linear_combination -(∫ t, t^(i+1) * F t ∂Beta.law a b) * he

theorem cancel {d z k r L x y m u v B R : ℝ}
    (hd : 0 < d) (hk : 0 ≤ k) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hs : k+r+z = d) (he : L*z = d-1)
    (hA : |x+(d-1)*y| ≤ B) (hB : |z*y+(k*u+r*v)| ≤ B)
    (hm : |d*m| ≤ B) (hu : |u-m| ≤ R) (hv : |v-m| ≤ 2*R) :
    |d*x| ≤ (2*d*L+1)*B + d*L*(k+2*r)*R := by
  have e : d*x = d*(x+(d-1)*y) - d*L*(z*y+(k*u+r*v)) +
      (L*(k+r))*(d*m) + d*L*(k*(u-m)+r*(v-m)) := by
    linear_combination d*y*he
  have es : L*(k+r) = d*L-d+1 := by linear_combination L*hs - he
  rw [e]
  calc
    _ ≤ |d*(x+(d-1)*y) - d*L*(z*y+(k*u+r*v))| +
        |(L*(k+r))*(d*m)| + |d*L*(k*(u-m)+r*(v-m))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (d*B+d*L*B) + L*(k+r)*B + d*L*(k*R+r*(2*R)) := by
      refine add_le_add (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_) ?_
      · rw [abs_mul,abs_of_pos hd]; exact mul_le_mul_of_nonneg_left hA hd.le
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ d*L)]
        exact mul_le_mul_of_nonneg_left hB (by positivity)
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ L*(k+r))]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ d*L)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
        · rw [abs_mul,abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left hu hk
        · rw [abs_mul,abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left hv hr
    _ = _ := by rw [es]; ring

theorem anchor (p : Plan) {x y m u v B : ℝ}
    (hA : |x+((p.d:ℝ)-1)*y| ≤ B)
    (hB : |p.z*y+(p.k*u+p.r*v)| ≤ B) (hm : |p.d*m| ≤ B)
    (hu : |u-m| ≤ 128^p.j*(B/(p.d:ℝ)^(5/4:ℝ)))
    (hv : |v-m| ≤ 2*(128^p.j*(B/(p.d:ℝ)^(5/4:ℝ)))) :
    |(p.d:ℝ)*x| ≤ upper p * B := by
  have hd : (0:ℝ) < p.d := by exact_mod_cast (show 0 < p.d by nlinarith [p.order,p.threshold])
  have hz : (0:ℝ) < p.z := by exact_mod_cast p.counts.2.2.1
  have he : p.L*p.z = (p.d:ℝ)-1 := div_mul_cancel₀ _ hz.ne'
  have hs : (p.k:ℝ)+p.r+p.z = p.d := by exact_mod_cast p.counts.1
  refine (cancel hd (Nat.cast_nonneg _) (Nat.cast_nonneg _) p.bound.1.le hs he hA hB hm hu hv).trans_eq ?_
  rw [show (5/4:ℝ) = 1/4+1 by norm_num, Real.rpow_add hd,Real.rpow_one,upper]
  field_simp
  <;> ring

end ProjectiveMomentLifting.HigherBeta
