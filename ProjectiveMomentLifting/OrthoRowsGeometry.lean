import ProjectiveMomentLifting.Quotient

/-! Normalized rows for a rank-one perturbation of the coordinate basis. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoRows

open Quotient
open scoped ComplexConjugate

variable {K : Type*} [RCLike K] {d : ℕ} {a : ℝ}

def row (K : Type*) [RCLike K] (d : ℕ) (u v : ℝ) : Square K d :=
  fun i j => if i = j then (u : K) else (v : K)

def e (K : Type*) [RCLike K] (d : ℕ) := row K d 1 0

def s (K : Type*) [RCLike K] (d : ℕ) : Vec K d :=
  fun _ => ((1 / Real.sqrt d : ℝ) : K)

def q (d : ℕ) (a : ℝ) : ℝ := a ^ 2 + (1 - a ^ 2) / d

def diag (d : ℕ) (a : ℝ) := (a + (1 - a) / d) / Real.sqrt (q d a)

def off (d : ℕ) (a : ℝ) := ((1 - a) / d) / Real.sqrt (q d a)

def w (K : Type*) [RCLike K] (d : ℕ) (a : ℝ) :=
  row K d (diag d a) (off d a)

def t (K : Type*) [RCLike K] (d : ℕ) :=
  row K d 0 (1 / Real.sqrt (d - 1 : ℝ))

def v (K : Type*) [RCLike K] (d : ℕ) (a : ℝ) :=
  row K d (-(off d a * Real.sqrt (d - 1 : ℝ))) (diag d a / Real.sqrt (d - 1 : ℝ))

theorem basis_e (K : Type*) [RCLike K] (d : ℕ) : Quotient.Basis (e K d) := by
  constructor <;> intro i j <;> simp [e, row, mul_ite, ite_mul, eq_comm]

theorem cast_row (K : Type*) [RCLike K] (d : ℕ) (u z : ℝ) (i j : Fin d) :
    row K d u z i j = ((row ℝ d u z i j : ℝ) : K) := by
  by_cases h : i = j <;> simp [row, h]

theorem dim_pos (hd : 3 ≤ d) : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)

theorem tail_pos (hd : 3 ≤ d) : 0 < (d : ℝ) - 1 := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem q_pos (hd : 3 ≤ d) (a : ℝ) : 0 < q d a := by
  have h := dim_pos hd
  have he : q d a = (1 + (d - 1 : ℝ) * a ^ 2) / d := by
    unfold q
    field_simp
    ring
  rw [he]
  exact div_pos (by have := tail_pos hd; positivity) h

theorem unit_s (K : Type*) [RCLike K] (hd : 3 ≤ d) : UnitVec (s K d) := by
  have h := dim_pos hd
  simp [UnitVec, s, RCLike.norm_ofReal, div_pow, Real.sq_sqrt h.le, h.ne']

theorem w_zero (K : Type*) [RCLike K] (hd : 3 ≤ d) (i : Fin d) :
    w K d 0 i = s K d := by
  have h := dim_pos hd
  have he : (1 / (d : ℝ)) / Real.sqrt (1 / d) = 1 / Real.sqrt d := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hp := Real.sqrt_pos.2 h
    field_simp
  funext j
  simp only [w, diag, off, q, row, s, zero_pow (by decide : 2 ≠ 0), sub_zero,
    zero_add, he, ite_self]

theorem w_one (K : Type*) [RCLike K] (hd : 3 ≤ d) (i : Fin d) :
    w K d 1 i = e K d i := by
  simp [w, diag, off, q, e, (dim_pos hd).ne']

theorem w_pos (K : Type*) [RCLike K] (hd : 3 ≤ d) (ha : 0 ≤ a) (ha' : a < 1)
    (i j : Fin d) : ∃ r : ℝ, 0 < r ∧ w K d a i j = (r : K) := by
  have hz := div_pos (sub_pos.mpr ha') (dim_pos hd)
  have hp := Real.sqrt_pos.2 (q_pos hd a)
  by_cases h : i = j
  · exact ⟨diag d a, div_pos (add_pos_of_nonneg_of_pos ha hz) hp, if_pos h⟩
  · exact ⟨off d a, div_pos hz hp, if_neg h⟩

theorem row_norm (K : Type*) [RCLike K] (u z : ℝ) (i : Fin d) :
    (∑ j, ‖row K d u z i j‖ ^ 2) = u ^ 2 + (d - 1 : ℝ) * z ^ 2 := by
  have he (j) : ‖row K d u z i j‖ ^ 2 = (if i = j then u ^ 2 - z ^ 2 else 0) + z ^ 2 := by
    by_cases h : i = j <;> simp [row, h, RCLike.norm_ofReal]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
  ring

theorem norm_coeff (hd : 3 ≤ d) (a : ℝ) :
    diag d a ^ 2 + (d - 1 : ℝ) * off d a ^ 2 = 1 := by
  have h := dim_pos hd
  have hp := q_pos hd a
  unfold diag off
  rw [div_pow, div_pow _ (Real.sqrt _), Real.sq_sqrt hp.le, ← mul_div_assoc,
    ← add_div, div_eq_iff hp.ne', one_mul]
  unfold q
  field_simp
  ring

theorem unit_w (K : Type*) [RCLike K] (hd : 3 ≤ d) (a : ℝ) (i : Fin d) :
    UnitVec (w K d a i) := by
  rw [UnitVec, w, row_norm, norm_coeff hd]

theorem unit_t (K : Type*) [RCLike K] (hd : 3 ≤ d) (i : Fin d) :
    UnitVec (t K d i) := by
  have h := tail_pos hd
  rw [UnitVec, t, row_norm, div_pow, Real.sq_sqrt h.le]
  field_simp

theorem unit_v (K : Type*) [RCLike K] (hd : 3 ≤ d) (a : ℝ) (i : Fin d) :
    UnitVec (v K d a i) := by
  have h := tail_pos hd
  rw [UnitVec, v, row_norm, neg_sq, mul_pow, div_pow, Real.sq_sqrt h.le,
    mul_div_cancel₀ _ h.ne', mul_comm (off d a ^ 2), add_comm]
  exact norm_coeff hd a

end ProjectiveMomentLifting.OrthoRows
