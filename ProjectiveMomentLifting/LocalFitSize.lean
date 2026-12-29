import ProjectiveMomentLifting.Rates

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open Rates

/-- Reserve room for two real coordinates per matrix entry. -/
lemma size {d N m : ℕ} (ha : admissible d N) (hm : m ≤ rankCap N) :
    ∃ n : ℕ, 0 < n ∧ n*m + (2*m^2+2) ≤ d ∧
      (10:ℝ) * (2*(m:ℝ)^2+2) ≤ slack d N * n := by
  obtain ⟨hN,hd,hp,hs⟩ := ha
  let r := repeats d N
  let M := rankCap N
  have hM : 2 ≤ M := by unfold M rankCap; omega
  have hr : 0 < (r:ℝ) := by exact_mod_cast hp
  have hu : (36:ℝ) * (slots N:ℝ) ≤ r := by
    simpa using (div_le_iff₀ hr).mp hs
  have hh : 36 * slots N ≤ r := by exact_mod_cast hu
  have hl : M + 1 ≤ slots N := by
    change M+1 ≤ M^2+1
    nlinarith
  have hslots : slots N ≤ d := by
    by_contra! h
    have he : repeats d N = 0 := by simp [repeats,Nat.sub_eq_zero_of_le h.le]
    omega
  have hcap : r*M + slots N ≤ d := by
    exact (Nat.add_le_add_right (Nat.div_mul_le_self (d - slots N) M) _).trans
      (Nat.sub_add_cancel hslots).le
  let n := r - (M + 1)
  have he : n + (M+1) = r := by unfold n; omega
  have hn : 0 < n := by omega
  have hn' : 2*r ≤ 3*n := by omega
  have hq : 2*m^2+2 ≤ 2*slots N := by
    change 2*m^2+2 ≤ 2*(M^2+1)
    have := Nat.pow_le_pow_left (show m ≤ M from hm) 2
    omega
  refine ⟨n,hn,?_,?_⟩
  · rw [← he,add_mul] at hcap
    have hx : slots N ≤ (M+1)*M := by
      change M^2+1 ≤ _
      nlinarith
    have := Nat.mul_le_mul_left n hm
    change n*m ≤ n*M at this
    omega
  · have hx : 2*(m:ℝ)^2+2 ≤ 2*(slots N:ℝ) := by exact_mod_cast hq
    have hy : 2*(r:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hn'
    change _ ≤ 36 * (slots N:ℝ) / r * n
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    nlinarith only [mul_le_mul_of_nonneg_right hx hr.le,
      mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) (slots N)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (slots N)) (Nat.cast_nonneg (α := ℝ) n)]

end ProjectiveMomentLifting.LocalFit
