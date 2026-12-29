import ProjectiveMomentLifting.CyclicRotateArithmetic
import ProjectiveMomentLifting.CyclicIdentity
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace ProjectiveMomentLifting.Cyclic.Rotation

def value (u : Quad) : ℝ := u.1 + u.2 * Real.sqrt 3

theorem value_scalar (c : ℤ) : value (scalar c) = (c:ℝ) := by
  simp [value, scalar]

theorem value_add (u v : Quad) : value (add u v) = value u + value v := by
  simp only [value, add, Int.cast_add]
  ring

theorem value_times (c : ℤ) (u : Quad) : value (times c u) = c * value u := by
  simp only [value, times, Int.cast_mul]
  ring

theorem value_mul (u v : Quad) : value (mul u v) = value u * value v := by
  simp only [value, mul, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  ring_nf
  rw [h]

theorem value_accumulate (f : ℕ → Quad) (n : ℕ) :
    value (accumulate f n) = ∑ i ∈ Finset.range n, value (f i) := by
  induction n with
  | zero => simp [accumulate, value_scalar]
  | succ n ih => rw [accumulate, value_add, ih, Finset.sum_range_succ]

theorem reduce_spec (d : Quad) (t : ℝ) (ht : value d = 16*t*(1-t)) (p : List ℤ) :
    value (reduce d p).1 + t * value (reduce d p).2 = 16^p.length * ev t p := by
  induction p with
  | nil => simp [reduce, value_scalar, ev]
  | cons c p ih =>
    simp only [reduce, value_add, value_scalar, value_times, value_mul, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one, List.length_cons, ht, ev]
    rw [pow_succ]
    linarith only [congrArg (fun r : ℝ => 16*t*r) ih]

theorem paired_spec (d : Quad) (t : ℝ) (ht : value d = 16*t*(1-t)) (p : List ℤ) :
    value (paired d p) = 16^p.length * (ev t p + ev (1-t) p) := by
  have hc : value d = 16*(1-t)*(1-(1-t)) := by rw [ht]; ring
  simp only [paired, value_add, value_times, Int.cast_ofNat]
  linarith only [reduce_spec d t ht p, reduce_spec d (1-t) hc p]

theorem frame_spec (j : ℕ) {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32)
    {t : ℝ} (ht : value (gap j) = 16*t*(1-t)) :
    value (frame k j) = 16^(k+1)*4^k *
      (zonal k 1 + 4*zonal k 0 + 2*(zonal k t + zonal k (1-t))) := by
  have hl : (leg k).length = k+1 := by simp [leg]
  obtain ⟨_,_,hs,hh⟩ := mode_correct hk hu
  rw [frame, value_add, value_scalar, value_times, paired_spec _ _ ht, hl]
  simp only [base, zonal, ev_one, ev_zero, hs, hh, Option.getD_some,
    Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat]
  field_simp
  ring

theorem normalized_row {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 32) :
    (∑ j : Fin 12, value (rowWeight j.val) * value (frame k j.val)) =
      24000 * (16^(k+1)*4^k) * multiplier k := by
  have h := congrArg value (exact_row hk hu)
  simp only [row, value_times, value_scalar, value_accumulate, value_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat] at h
  rw [← Fin.sum_univ_eq_sum_range (fun j => value (rowWeight j) * value (frame k j)) 12] at h
  unfold multiplier
  rw [two_mul, pow_add (4:ℝ) k k]
  field_simp
  linarith only [congrArg (fun r : ℝ => r * 4^k) h]

end ProjectiveMomentLifting.Cyclic.Rotation
