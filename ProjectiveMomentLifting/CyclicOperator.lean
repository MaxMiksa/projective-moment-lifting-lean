import ProjectiveMomentLifting.CyclicModes

noncomputable section
namespace ProjectiveMomentLifting.Cyclic

def operator (t : Samples) (i : Fin 12) : ℝ :=
  (2000 * (dc i * coeff dc t) +
   1193 * (cosOne i * coeff cosOne t + sinOne i * coeff sinOne t) +
   880 * (cosTwo i * coeff cosTwo t + sinTwo i * coeff sinTwo t)) / 24000

theorem pairing (s t : Samples) : (∑ i, s i * operator t i)/12 = form s t := by
  have aux (v : Samples) (a : ℝ) :
      ∑ i, s i * (a * (v i * coeff v t)) = a * (coeff v s * coeff v t) := by
    conv_rhs => rw [coeff, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  simp only [operator, form, mul_div_assoc', div_eq_mul_inv, ← mul_assoc (s _) _ (24000:ℝ)⁻¹,
    ← Finset.sum_mul, mul_add,
    Finset.sum_add_distrib, aux]
  ring

theorem form_nonneg (t : Samples) : 0 ≤ form t t := by
  unfold form
  simp only [← sq]
  positivity

theorem coeff_sub (v t s : Samples) (x : ℝ) :
    coeff v (fun i => t i - x*s i) = coeff v t - x*coeff v s := by
  simp only [coeff, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm x]

theorem sign_cauchy (s t : Samples) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    form s t ^ 2 ≤ form t t := by
  have h (x : ℝ) : 0 ≤ form t t - 2*x*form s t + x^2*form s s := by
    convert form_nonneg (fun i => t i - x*s i) using 1
    simp only [form, coeff_sub]
    ring
  linarith [h (form s t), mul_le_mul_of_nonneg_left (sign_bound s hs) (sq_nonneg (form s t))]

theorem orbit_bound (t : Samples) :
    ((∑ i, |operator t i|)/12)^2 ≤ form t t := by
  let s : Samples := fun i => if 0 ≤ operator t i then 1 else -1
  have hs (i) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
  have he (i) : |operator t i| = s i * operator t i := by
    unfold s
    split
    · simp [abs_of_nonneg, *]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
  simp_rw [he]
  rw [pairing]
  exact sign_cauchy s t hs

end ProjectiveMomentLifting.Cyclic
