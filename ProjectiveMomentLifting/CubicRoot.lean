import ProjectiveMomentLifting.Curves
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace ProjectiveMomentLifting.SeedField
open Curves Polynomial

private def tail (R : Type) [CommRing R] : R[X] :=
  Polynomial.C 2 * X^2 - Polynomial.C 8 * X - Polynomial.C 12

def equation (R : Type) [CommRing R] : R[X] := X^3 + tail R

private theorem tail_lt (R : Type) [CommRing R] [Nontrivial R] :
    (tail R).natDegree < 3 := by
  unfold tail
  have h := natDegree_C_mul_le (2 : R) (X^2)
  have g := natDegree_C_mul_le (8 : R) X
  rw [natDegree_X_pow] at h
  rw [natDegree_X] at g
  refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_) <;> omega
  · simp

theorem monic (R : Type) [CommRing R] [Nontrivial R] : (equation R).Monic := by
  apply monic_X_pow_add
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (tail_lt R))

theorem equation_degree (R : Type) [CommRing R] [Nontrivial R] :
    (equation R).natDegree = 3 := by
  unfold equation
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact tail_lt R

theorem annihilates : aeval (2*rho) (equation ℚ) = 0 := by
  have h := rho_spec.2
  unfold cubic at h
  simp [equation,tail]
  linear_combination 4*h

theorem integral : IsIntegral ℚ (2*rho) := ⟨equation ℚ,monic ℚ,annihilates⟩

private theorem mod_five (x : ZMod 5) :
    x^3 + (2*x^2 - 8*x - 12) ≠ 0 := by
  fin_cases x <;> decide

theorem no_root (x : ℚ) : ¬ (equation ℚ).IsRoot x := by
  intro hr
  have he : x^3 + (2*x^2 - 8*x - 12) = 0 := by
    simpa [IsRoot,equation,tail] using hr
  have hi : IsIntegral ℤ x := by
    refine ⟨equation ℤ,monic ℤ,?_⟩
    simpa [equation,tail] using he
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← hz] at he
  have hz' : z^3 + (2*z^2 - 8*z - 12) = 0 := by
    apply (Int.castRingHom ℚ).injective_int
    simpa using he
  apply mod_five (z : ZMod 5)
  simpa using congrArg (Int.castRingHom (ZMod 5)) hz'

theorem irreducible : Irreducible (equation ℚ) := by
  rw [(monic ℚ).irreducible_iff_natDegree]
  constructor
  · intro h
    have hd := equation_degree ℚ
    rw [h,natDegree_one] at hd
    contradiction
  intro f g hf hg hfg
  have hd := equation_degree ℚ
  rw [← hfg,natDegree_mul hf.ne_zero hg.ne_zero] at hd
  have aux : ∀ p : ℚ[X], p.Monic → p ∣ equation ℚ → p.natDegree ≠ 1 := by
    intro p hm hp he
    have he' : p.degree = 1 := by rw [degree_eq_natDegree hm.ne_zero,he]; rfl
    obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one he'
    exact no_root x (hx.dvd hp)
  have h1 := aux f hf ⟨g,hfg.symm⟩
  have h2 := aux g hg ⟨f,by rw [mul_comm,hfg]⟩
  omega

theorem minpoly_eq : minpoly ℚ (2*rho) = equation ℚ :=
  (minpoly.eq_of_irreducible_of_monic irreducible annihilates (monic ℚ)).symm

theorem degree : (minpoly ℚ (2*rho)).natDegree = 3 := by
  rw [minpoly_eq,equation_degree]

end ProjectiveMomentLifting.SeedField
