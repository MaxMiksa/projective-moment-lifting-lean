import ProjectiveMomentLifting.OrthoRowsGeometry

/-! Testing row moments against arbitrary matrices. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoRows

open Quotient
open scoped ComplexConjugate

variable {K : Type*} [RCLike K] {d : ℕ} {a : ℝ}

private theorem interchange (f : Fin d → Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

private theorem expand_Q (A : Square K d) (x : Vec K d) :
    Q A x = ∑ j, ∑ k, RCLike.re (A j k * (x k * conj (x j))) := by
  simp only [Q, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (conj _), mul_assoc]

theorem sum_Q_basis (A : Square K d) {M : Square K d} (h : Quotient.Basis M) :
    (∑ i, Q A (M i)) = ∑ i, RCLike.re (A i i) := by
  simp_rw [expand_Q]
  rw [interchange]
  apply Finset.sum_congr rfl
  intro j _
  have he (k : Fin d) : (∑ i, RCLike.re (A j k * (M i k * conj (M i j)))) =
      if k = j then RCLike.re (A j k) else 0 := by
    rw [← map_sum, ← Finset.mul_sum, h.1 k j]
    split <;> simp
  simp only [he]
  simp

private theorem real_Q (A : Square K d) (x : Vec ℝ d) :
    Q A (fun j => (x j : K)) = ∑ j, ∑ k, x j * x k * RCLike.re (A j k) := by
  rw [expand_Q]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.conj_ofReal, mul_comm (A j k), mul_comm (x k : K), ← RCLike.ofReal_mul,
    RCLike.re_ofReal_mul]

private theorem row_Q (A : Square K d) (u z : ℝ) (i : Fin d) :
    Q A (row K d u z i) =
      ∑ j, ∑ k, row ℝ d u z i j * row ℝ d u z i k * RCLike.re (A j k) := by
  rw [← real_Q]
  exact congrArg (Q A) (funext (cast_row K d u z i))

private theorem sum_row_Q (A : Square K d) (u z : ℝ) :
    (∑ i, Q A (row K d u z i)) =
      ∑ j, ∑ k, (∑ i, row ℝ d u z i j * row ℝ d u z i k) * RCLike.re (A j k) := by
  simp_rw [row_Q, Finset.sum_mul]
  rw [interchange]

private theorem row_gram (b z : ℝ) (j k : Fin d) :
    (∑ i, row ℝ d (b + z) z i j * row ℝ d (b + z) z i k) =
      (if j = k then b ^ 2 else 0) + (2 * b * z + d * z ^ 2) := by
  have he (i l : Fin d) : row ℝ d (b + z) z i l = (if i = l then b else 0) + z := by
    by_cases h : i = l <;> simp [row, h]
  simp_rw [he, add_mul, mul_add, Finset.sum_add_distrib]
  by_cases h : j = k <;> simp [ite_mul, mul_ite, h, Ne.symm, pow_two] <;> ring

theorem gram_w (hd : 3 ≤ d) (a : ℝ) (j k : Fin d) :
    q d a * (∑ i, w ℝ d a i j * w ℝ d a i k) =
      (if j = k then a ^ 2 else 0) + (1 - a ^ 2) / d := by
  have h := dim_pos hd
  have hp := q_pos hd a
  have hr := Real.sqrt_pos.2 hp
  have he : diag d a = a / Real.sqrt (q d a) + off d a := add_div _ _ _
  rw [w, he, row_gram, mul_add]
  congr 1
  · rw [div_pow, Real.sq_sqrt hp.le, mul_ite, mul_div_cancel₀ _ hp.ne', mul_zero]
  · unfold off
    field_simp
    generalize hr' : Real.sqrt (q d a) = r
    have hh : q d a = r ^ 2 := by rw [← hr', Real.sq_sqrt hp.le]
    rw [hh]
    ring

/-- Entrywise preservation of the two projections. -/
theorem rotation (hd : 3 ≤ d) (a : ℝ) (i j k : Fin d) :
    w ℝ d a i j * w ℝ d a i k + v ℝ d a i j * v ℝ d a i k =
      e ℝ d i j * e ℝ d i k + t ℝ d i j * t ℝ d i k := by
  have h := tail_pos hd
  have hr := Real.sqrt_pos.2 h
  have hn := norm_coeff hd a
  have hs := Real.sq_sqrt h.le
  unfold w v e t row
  split_ifs <;> simp
  · nlinarith [congrArg (fun r => off d a ^ 2 * r) hs]
  · field_simp <;> ring
  · field_simp <;> ring
  · field_simp
    nlinarith [congrArg (fun r => off d a ^ 2 * r) hs]

theorem Q_rotation (hd : 3 ≤ d) (a : ℝ) (A : Square K d) (i : Fin d) :
    Q A (w K d a i) + Q A (v K d a i) = Q A (e K d i) + Q A (t K d i) := by
  simp only [w, v, e, t, row_Q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← add_mul]
  exact congrArg (fun r => r * RCLike.re (A j k)) (rotation hd a i j k)

theorem sum_Q_w (hd : 3 ≤ d) (a : ℝ) (A : Square K d) :
    q d a * (∑ i, Q A (w K d a i)) =
      a ^ 2 * (∑ i, RCLike.re (A i i)) + (1 - a ^ 2) * Q A (s K d) := by
  have hs : Q A (s K d) = ∑ j, ∑ k, (1 / (d : ℝ)) * RCLike.re (A j k) := by
    have he : 1 / Real.sqrt d * (1 / Real.sqrt d) = 1 / (d : ℝ) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (dim_pos hd).le]
    simpa only [s, he] using real_Q A (fun _ => 1 / Real.sqrt d)
  have ht : a ^ 2 * (∑ i, RCLike.re (A i i)) =
      ∑ j, ∑ k, (if j = k then a ^ 2 else 0) * RCLike.re (A j k) := by
    simp [ite_mul, Finset.mul_sum]
  rw [w, sum_row_Q, hs, ht]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hg := gram_w hd a j k
  unfold w at hg
  rw [← mul_assoc, hg, add_mul, ← mul_assoc, mul_one_div]

end ProjectiveMomentLifting.OrthoRows
