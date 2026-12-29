import ProjectiveMomentLifting.ExpansionProjection

noncomputable section
namespace ProjectiveMomentLifting.Expansion
open Cyclic
variable {P : ℕ → ℝ → ℝ}

theorem low_energy (h : Family P) (k : ℕ) (hl : 2 ≤ k) (hu : k ≤ 32) :
    (coeff P k)^2/(4*(k:ℝ)+1) = Cyclic.modeEnergy k := by
  rw [mode_integral k hu,coeff,a,h.low k hl hu]
  have hn : 4*(k:ℝ)+1 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem low_total (h : Family P) :
    (∑ k ∈ Finset.Icc 2 32, (coeff P k)^2/(4*(k:ℝ)+1)) =
      ∑ i ∈ Finset.range 31, modeEnergy (i+2) := by
  rw [show Finset.Icc 2 32 = Finset.Ico 2 (33:ℕ) by decide,
    Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.add_comm 2 i]
  exact low_energy h _ (by omega) (by omega)

theorem tail (h : Family P) (N : ℕ) :
    (∑ k ∈ Finset.Icc 33 N, (coeff P k)^2/(4*(k:ℝ)+1)) ≤ Cyclic.residual := by
  let s := Finset.Icc 2 32 ∪ Finset.Icc 33 N
  have hd : Disjoint (Finset.Icc 2 32) (Finset.Icc 33 N) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [Finset.mem_Icc] at hi hj
    omega
  have e : 0 ≤ ∫ r in (0:ℝ)..1, (error P s r)^2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  rw [finite_identity h s,Finset.sum_union hd,low_total h] at e
  rw [residual_formula]
  linarith

end ProjectiveMomentLifting.Expansion
