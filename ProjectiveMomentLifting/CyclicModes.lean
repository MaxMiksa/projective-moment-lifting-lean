import ProjectiveMomentLifting.CyclicSigns
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace ProjectiveMomentLifting.Cyclic

theorem both_spec {f : ℤ → Bool} (h : both f = true) {x : ℤ} (hx : x = 1 ∨ x = -1) :
    f x = true := by
  obtain ⟨hp,hn⟩ := Bool.and_eq_true_iff.mp h
  rcases hx with rfl|rfl
  · exact hp
  · exact hn

theorem verify_spec {r a b c d e f g : ℤ} (h : verify r a b c d e f g = true) :
    100000 * (2000*(r:ℝ)^2 + 1193*((a:ℝ)^2 + 3*(b:ℝ)^2 + (c:ℝ)^2 + 3*(d:ℝ)^2) +
    880*((e:ℝ)^2 + 3*(f:ℝ)^2)) + 2386*(g:ℝ) ≤ 28800000000 := by
  unfold verify at h
  exact_mod_cast of_decide_eq_true h

theorem modes_spec {r a b c d e f : ℤ} (h : checkModes r a b c d e f = true) :
    2000*(r:ℝ)^2 + 1193*(((a:ℝ) + Real.sqrt 3*b)^2 + ((c:ℝ) + Real.sqrt 3*d)^2) +
    880*((e:ℝ)^2 + (Real.sqrt 3*f)^2) ≤ 288000 := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  have l := verify_spec hl
  have u := verify_spec hu
  push_cast at l u
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have z := Real.sqrt_nonneg 3
  have h1 : 173205 ≤ 100000 * Real.sqrt 3 := by nlinarith
  have h2 : 100000 * Real.sqrt 3 ≤ 173206 := by nlinarith
  have aux (v : ℝ) : (Real.sqrt 3)^2 * v^2 = 3*v^2 := by rw [h3]
  rcases le_total 0 ((a:ℝ)*b + c*d) with hp|hn
  · linarith only [u, mul_le_mul_of_nonneg_right h2 hp, aux b, aux d, aux f]
  · linarith only [l, mul_le_mul_of_nonpos_right h1 hn, aux b, aux d, aux f]

abbrev Samples := Fin 12 → ℝ

def dc : Samples := fun _ => 1
def cosOne : Samples :=
  ![2, Real.sqrt 3, 1, 0, -1, -Real.sqrt 3, -2, -Real.sqrt 3, -1, 0, 1, Real.sqrt 3]
def sinOne : Samples :=
  ![0, 1, Real.sqrt 3, 2, Real.sqrt 3, 1, 0, -1, -Real.sqrt 3, -2, -Real.sqrt 3, -1]
def cosTwo : Samples := ![2, 1, -1, -2, -1, 1, 2, 1, -1, -2, -1, 1]
def sinTwo : Samples :=
  ![0, Real.sqrt 3, Real.sqrt 3, 0, -Real.sqrt 3, -Real.sqrt 3,
    0, Real.sqrt 3, Real.sqrt 3, 0, -Real.sqrt 3, -Real.sqrt 3]

def coeff (v s : Samples) := ∑ i, v i * s i

def form (s t : Samples) :=
  (2000 * (coeff dc s * coeff dc t) +
   1193 * (coeff cosOne s * coeff cosOne t + coeff sinOne s * coeff sinOne t) +
   880 * (coeff cosTwo s * coeff cosTwo t + coeff sinTwo s * coeff sinTwo t)) / 288000

set_option maxHeartbeats 2000000 in
theorem sign_bound (s : Samples) (hs : ∀ i, s i = 1 ∨ s i = -1) : form s s ≤ 1 := by
  have lift (i : Fin 12) : ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ (z:ℝ) = s i := by
    rcases hs i with h|h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  choose z hz he using lift
  have aux := both_spec (both_spec (both_spec (both_spec (both_spec (both_spec (both_spec (both_spec (both_spec (both_spec (both_spec (both_spec (signTable) (hz 0)) (hz 1)) (hz 2)) (hz 3)) (hz 4)) (hz 5)) (hz 6)) (hz 7)) (hz 8)) (hz 9)) (hz 10)) (hz 11)
  unfold pattern at aux
  have h := modes_spec aux
  push_cast at h
  simp only [he] at h
  unfold form
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 288000)).mpr
  norm_num [ coeff, dc, cosOne, sinOne, cosTwo, sinTwo, Fin.sum_univ_succ]
  convert h using 1 <;> ring!

end ProjectiveMomentLifting.Cyclic
