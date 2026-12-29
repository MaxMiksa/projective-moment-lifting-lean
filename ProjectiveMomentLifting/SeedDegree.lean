import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace ProjectiveMomentLifting.SeedField
open IntermediateField Polynomial

def low (u x : ℝ) : Prop := ∃ a b c : ℤ, x = a + b*u + c*u^2
def mid (u x : ℝ) : Prop :=
  ∃ a b : ℝ, low u a ∧ low u b ∧ x = a + b*Real.sqrt 3

variable {u : ℝ} (hi : IsIntegral ℚ u) (hd : (minpoly ℚ u).natDegree = 3)

include hi hd in
theorem base {a b c : ℤ} (e : (a:ℝ) + b*u + c*u^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let p : ℚ[X] := C (a:ℚ) + C (b:ℚ)*X + C (c:ℚ)*X^2
  have he : aeval u p = 0 := by simpa [p] using e
  have hp : p.natDegree ≤ 2 := by
    unfold p
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · simp
      exact (natDegree_C_mul_le _ _).trans (by simp)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hz : p = 0 := by
    by_contra hn
    have hl := minpoly.degree_le_of_ne_zero ℚ u hn he
    rw [degree_eq_natDegree (minpoly.ne_zero hi),degree_eq_natDegree hn,hd] at hl
    have : 3 ≤ p.natDegree := by exact_mod_cast hl
    omega
  have hc (n : ℕ) : p.coeff n = 0 := by rw [hz,coeff_zero]
  have h₁ := hc 0
  have h₂ := hc 1
  have h₃ := hc 2
  simp only [p,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at h₁ h₂ h₃
  norm_num at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

private theorem nonsquare {n : ℕ} (h : n = 3 ∨ n = 11 ∨ n = 33) : ¬IsSquare n := by
  rintro ⟨k,hk⟩
  have hl : k ≤ 5 := by
    by_contra! hn
    have : 6 ≤ k := by omega
    nlinarith [show n ≤ 33 by omega]
  interval_cases k <;> omega

private theorem low_mem {a : ℝ} (ha : low u a) : a ∈ ℚ⟮u⟯ := by
  obtain ⟨r,s,t,rfl⟩ := ha
  have h := mem_adjoin_simple_self ℚ u
  exact add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) h))
    (mul_mem (intCast_mem _ _) (pow_mem h _))

include hi hd in
private theorem no_square {x : ℝ} (hx : x ∈ ℚ⟮u⟯) {n : ℕ}
    (hn : n = 3 ∨ n = 11 ∨ n = 33) (he : x^2 = (n:ℝ)) : False := by
  let K := ℚ⟮u⟯
  let y : K := ⟨x,hx⟩
  have hy : y^2 = (n:K) := by
    apply Subtype.ext
    simpa [y] using he
  have hi' : IsIntegral ℚ y := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hy,← map_natCast (algebraMap ℚ K)]
    exact isIntegral_algebraMap
  have he' : aeval y (X^2-C (n:ℚ)) = 0 := by simp [hy]
  have hp : (minpoly ℚ y).natDegree ≤ 2 := by
    have hnz : X^2-C (n:ℚ) ≠ 0 := (monic_X_pow_sub_C _ (by decide : (2:ℕ) ≠ 0)).ne_zero
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ y he') hnz).trans natDegree_X_pow_sub_C.le
  have hf := Module.finrank_mul_finrank ℚ ℚ⟮y⟯ K
  rw [IntermediateField.adjoin.finrank hi',
      show Module.finrank ℚ K = 3 from (IntermediateField.adjoin.finrank hi).trans hd] at hf
  have h₁ : (minpoly ℚ y).natDegree = 1 := by
    have hpos := minpoly.natDegree_pos hi'
    by_contra h
    rw [show (minpoly ℚ y).natDegree = 2 by omega] at hf
    omega
  obtain ⟨q,hq⟩ := minpoly.natDegree_eq_one_iff.mp h₁
  apply nonsquare hn
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨q,?_⟩
  apply (algebraMap ℚ K).injective
  rw [map_natCast,map_mul,hq,← sq,hy]

include hi hd in
private theorem separate {a b : ℝ} (ha : a ∈ ℚ⟮u⟯) (hb : b ∈ ℚ⟮u⟯)
    (e : a + b*Real.sqrt 3 = 0) : a = 0 ∧ b = 0 := by
  by_cases h : b = 0
  · exact ⟨by simpa [h] using e,h⟩
  have he : -a/b = Real.sqrt 3 := (div_eq_iff h).mpr (by linarith)
  exact (no_square hi hd (div_mem (neg_mem ha) hb) (Or.inl rfl)
    (by rw [he]; norm_num [Real.sq_sqrt])).elim

include hi hd in
theorem first {a b : ℝ} (ha : low u a) (hb : low u b)
    (e : a + b*Real.sqrt 3 = 0) : a = 0 ∧ b = 0 :=
  separate hi hd (low_mem ha) (low_mem hb) e

include hi hd in
private theorem independent {a b c : ℝ} (ha : a ∈ ℚ⟮u⟯) (hb : b ∈ ℚ⟮u⟯)
    (hc : c ∈ ℚ⟮u⟯) (e : a + b*Real.sqrt 3 + c*Real.sqrt 33 = 0) : c = 0 := by
  have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₃₃ : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have he : (a+b*Real.sqrt 3)^2 = 33*c^2 := by
    rw [show a+b*Real.sqrt 3 = -(c*Real.sqrt 33) by linarith,neg_sq,mul_pow,h₃₃,mul_comm]
  have h : a^2 + 3*b^2 - 33*c^2 + (2*a*b)*Real.sqrt 3 = 0 := by
    linear_combination he - b^2*h₃
  have h₂ : (2:ℝ) ∈ ℚ⟮u⟯ := by exact_mod_cast IntermediateField.natCast_mem ℚ⟮u⟯ 2
  have h3 : (3:ℝ) ∈ ℚ⟮u⟯ := by exact_mod_cast IntermediateField.natCast_mem ℚ⟮u⟯ 3
  have h33 : (33:ℝ) ∈ ℚ⟮u⟯ := by exact_mod_cast IntermediateField.natCast_mem ℚ⟮u⟯ 33
  obtain ⟨hl,hr⟩ := separate hi hd
    (sub_mem (add_mem (pow_mem ha 2) (mul_mem h3 (pow_mem hb 2))) (mul_mem h33 (pow_mem hc 2)))
    (mul_mem (mul_mem h₂ ha) hb) h
  classical
  by_contra hn
  rcases mul_eq_zero.mp hr with h₁|h₁
  · have h₀ := (mul_eq_zero.mp h₁).resolve_left (by norm_num)
    rw [h₀] at hl
    apply no_square hi hd (div_mem hb hc) (n := 11) (Or.inr (Or.inl rfl))
    rw [div_pow,div_eq_iff (pow_ne_zero _ hn)]
    norm_num
    linarith
  rw [h₁] at hl
  apply no_square hi hd (div_mem ha hc) (n := 33) (Or.inr (Or.inr rfl))
  rw [div_pow,div_eq_iff (pow_ne_zero _ hn)]
  norm_num
  linarith

include hi hd in
theorem second {a b : ℝ} (ha : mid u a) (hb : mid u b)
    (e : a + b*Real.sqrt 33 = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨p,q,hp,hq,ea⟩ := ha
  obtain ⟨r,s,hr,hs,eb⟩ := hb
  have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (3:ℝ) ∈ ℚ⟮u⟯ := by exact_mod_cast IntermediateField.natCast_mem ℚ⟮u⟯ 3
  have he : p*r - 3*q*s + (q*r-p*s)*Real.sqrt 3 + (r^2-3*s^2)*Real.sqrt 33 = 0 := by
    rw [ea,eb] at e
    linear_combination (r-s*Real.sqrt 3)*e + (q*s+s^2*Real.sqrt 33)*h₃
  have hp' := low_mem hp
  have hq' := low_mem hq
  have hr' := low_mem hr
  have hs' := low_mem hs
  have hc := independent hi hd
    (sub_mem (mul_mem hp' hr') (mul_mem (mul_mem h3 hq') hs'))
    (sub_mem (mul_mem hq' hr') (mul_mem hp' hs'))
    (sub_mem (pow_mem hr' 2) (mul_mem h3 (pow_mem hs' 2))) he
  have hzero : b = 0 := by
    have f : b*(r + (-s)*Real.sqrt 3) = 0 := by
      rw [eb]
      linear_combination hc - s^2*h₃
    rcases mul_eq_zero.mp f with h|h
    · exact h
    obtain ⟨hr₀,hs₀⟩ := separate hi hd hr' (neg_mem hs') h
    simp [eb,hr₀,neg_eq_zero.mp hs₀]
  exact ⟨by simpa [hzero] using e,hzero⟩

end ProjectiveMomentLifting.SeedField
