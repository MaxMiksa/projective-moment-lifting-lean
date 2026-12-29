import ProjectiveMomentLifting.CyclicProjective
import ProjectiveMomentLifting.CompressionBound
import ProjectiveMomentLifting.RealTestHaar

namespace ProjectiveMomentLifting.Coupling
open Quotient Cyclic

def Tests (C : ℝ) : Prop :=
  ∀ f : JointBound.Space → ℝ, Measurable f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
    (∀ x, f (-x) = f x) →
    (∀ A : Fin 3 → JointBound.Space, Orthonormal ℝ A → |∑ i, f (A i)| ≤ 1) →
    ∀ (ι : Type) [Fintype ι] (a b : Law ι) (v : ι → Vec ℝ 3),
    (∀ i, UnitVec (v i)) → EqualMoment a b v →
    |∑ i, ((a.w i - b.w i)/2) * f (Sampling.vector (v i))| ≤ C

variable {C : ℝ}

theorem Tests.nonneg (h : Tests C) : 0 ≤ C := by
  let a : Law (Fin 1) := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  let v := fun _ : Fin 1 => plane (K := ℝ) (0:Fin 3) 1 1 0
  have hv : ∀ i, UnitVec (v i) := fun _ =>
    plane_unit (by decide : (0:Fin 3) ≠ 1) (by norm_num)
  have e := h (fun _ => 0) measurable_const ⟨0,by simp⟩ (by simp)
    (by simp) _ a a v hv (fun _ _ => rfl)
  simpa using e

/-- A zero-mass signed vector is the half-difference of two laws
scaled by its total variation. The zero vector needs no normalization. -/
theorem signed {ι : Type} [Fintype ι] (v : ι → Vec ℝ 3) (g : ι → ℝ)
    (test : ∀ a b : Law ι, EqualMoment a b v →
      |∑ i, ((a.w i - b.w i)/2) * g i| ≤ C)
    (c : ι → ℝ) (mass : ∑ i, c i = 0)
    (mom : ∀ j k, ∑ i, c i * (v i j * v i k) = 0) :
    |∑ i, c i * g i| ≤ C * ∑ i, |c i| := by
  let m := ∑ i, |c i|
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases hm.eq_or_lt with h|h
  · have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (c i))).mp h.symm
    have e (i) : c i = 0 := abs_eq_zero.mp (z i (Finset.mem_univ i))
    simp [e]
  let a : Law ι := ⟨fun i => (|c i| + c i)/m,
    fun i => div_nonneg (by linarith [neg_le_abs (c i)]) h.le,by
      rw [← Finset.sum_div,Finset.sum_add_distrib,mass,add_zero]
      exact div_self h.ne'⟩
  let b : Law ι := ⟨fun i => (|c i| - c i)/m,
    fun i => div_nonneg (sub_nonneg.mpr (le_abs_self _)) h.le,by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,mass,sub_zero]
      exact div_self h.ne'⟩
  have eq (i) : a.w i - b.w i = 2*c i/m := by
    simp only [a,b]
    ring
  have he : EqualMoment a b v := by
    intro j k
    rw [← sub_eq_zero,← Finset.sum_sub_distrib]
    simp_rw [← sub_mul,eq,div_mul_eq_mul_div,mul_assoc,← Finset.sum_div,
      ← Finset.mul_sum,mom,mul_zero,zero_div]
  have hh := test a b he
  have e (i) : (a.w i - b.w i)/2 * g i = c i * g i / m := by rw [eq]; ring
  simp_rw [e,← Finset.sum_div,abs_div,abs_of_pos h] at hh
  exact (div_le_iff₀ h).mp hh

end ProjectiveMomentLifting.Coupling
