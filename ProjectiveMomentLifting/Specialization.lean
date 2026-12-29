import ProjectiveMomentLifting.SeedPlace
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.LocalRing.Subring
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A specialization of a real subring at a prime extends to a valuation
on the ambient field. The order on local subrings is domination, not
mere inclusion: an element becoming a unit must already have been a unit. -/

noncomputable section
namespace ProjectiveMomentLifting.Residues

open IsLocalRing

attribute [local instance 10000] Subalgebra.algebra

/-- A unit in a chain union has an inverse at some finite stage. -/
private theorem upperLocal (C : Set (LocalSubring ℝ)) (hc : IsChain (· ≤ ·) C)
    (hn : C.Nonempty) : BddAbove C := by
  letI : Nonempty C := hn.to_subtype
  let T : C → Subring ℝ := fun i => i.val.toSubring
  have dir : Directed (· ≤ ·) T := by
    intro i j
    rcases hc.directedOn i.val i.property j.val j.property with ⟨k,hk,hi,hj⟩
    exact ⟨⟨k,hk⟩,LocalSubring.toSubring_mono hi,LocalSubring.toSubring_mono hj⟩
  let U := ⨆ i, T i
  have hu (i : C) : T i ≤ U := le_iSup T i
  have hl : IsLocalRing U := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed dir).mp hx
    let a : i.val.toSubring := ⟨x,hi⟩
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h|h
    · exact Or.inl (h.map (Subring.inclusion (hu i)))
    · right
      have he := h.map (Subring.inclusion (hu i))
      rw [map_sub,map_one] at he
      exact he
  refine ⟨{ toSubring := U, isLocalRing := hl },?_⟩
  intro B hB
  let i : C := ⟨B,hB⟩
  refine LocalSubring.le_def.mpr ⟨hu i,⟨?_⟩⟩
  intro a ha
  obtain ⟨b,hb⟩ := ha.exists_right_inv
  obtain ⟨j,hj⟩ := (Subring.mem_iSup_of_directed dir).mp b.property
  obtain ⟨k,hk,hi,hj'⟩ := hc.directedOn B hB j.val j.property
  obtain ⟨h,hh⟩ := LocalSubring.le_def.mp hi
  apply isUnit_of_map_unit (Subring.inclusion h) a
  refine isUnit_iff_exists_inv.mpr ⟨⟨b.val,LocalSubring.toSubring_mono hj' hj⟩,?_⟩
  exact Subtype.ext (congrArg (fun x : U => x.val) hb)

private theorem prime_pull (A : Subring ℝ) (I : Ideal A) [I.IsPrime] (a : A) :
    Subring.inclusion (LocalSubring.le_ofPrime A I) a ∈
      maximalIdeal (LocalSubring.ofPrime A I).toSubring ↔ a ∈ I := by
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff
    (LocalSubring.ofPrime A I).toSubring I a

/-- A prime contracting to the maximal ideal makes the localization
a dominating local subring, hence gives no enlargement at a maximal object. -/
private theorem max_contains (B : LocalSubring ℝ) (hb : IsMax B)
    (T : Subalgebra B.toSubring ℝ) (P : Ideal T) [P.IsPrime]
    (hp : Ideal.comap (algebraMap B.toSubring T) P = maximalIdeal B.toSubring) :
    T.toSubring ≤ B.toSubring := by
  let U := LocalSubring.ofPrime T.toSubring P
  have hu : T.toSubring ≤ U.toSubring := LocalSubring.le_ofPrime _ _
  have he : B ≤ U := by
    refine LocalSubring.le_def.mpr ⟨fun x hx => hu (T.algebraMap_mem (⟨x,hx⟩ : B.toSubring)),⟨?_⟩⟩
    intro a ha
    apply Classical.byContradiction
    intro h
    have hh : a ∈ maximalIdeal B.toSubring := h
    rw [← hp] at hh
    exact (prime_pull T.toSubring P (algebraMap B.toSubring T a)).mpr hh ha
  exact hu.trans (LocalSubring.toSubring_mono (hb he))

private theorem max_integral (B : LocalSubring ℝ) (hb : IsMax B) (x : ℝ)
    (hx : IsIntegral B.toSubring x) : x ∈ B.toSubring := by
  let T := integralClosure B.toSubring ℝ
  have he : Ideal.comap (algebraMap B.toSubring T) ⊥ ≤ maximalIdeal B.toSubring := by
    intro a ha
    have he : algebraMap B.toSubring T a = 0 := ha
    have hh : a = 0 := Subtype.ext (congrArg (fun b : T => b.val) he)
    rw [hh]
    exact Ideal.zero_mem _
  obtain ⟨P,_,hi,hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (maximalIdeal B.toSubring) (⊥ : Ideal T) he
  exact max_contains B hb T P hp hx

open Polynomial

/-- If neither x nor its inverse belongs to B, every relation on x has
nonunit constant term: reversing a relation with unit constant term would
make the inverse integral. Thus evaluation at zero modulo the maximal
ideal descends to B[x], contradicting maximality. -/
private theorem max_inv (B : LocalSubring ℝ) (hb : IsMax B) (x : ℝ)
    (hx : x ∉ B.toSubring) : x⁻¹ ∈ B.toSubring := by
  by_contra hn
  have hz : x ≠ 0 := by rintro rfl; exact hx B.toSubring.zero_mem
  let t := aeval (R := B.toSubring) x
  let J := Ideal.comap (evalRingHom (0 : B.toSubring)) (maximalIdeal B.toSubring)
  have hk : RingHom.ker t.rangeRestrict ≤ J := by
    intro p hp
    have hzero : aeval x p = 0 := congrArg (fun a : t.range => a.val)
      (show t.rangeRestrict p = 0 from hp)
    change ¬ IsUnit (p.eval 0)
    intro hu
    have hc : p.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hu.ne_zero
    obtain ⟨a,ha⟩ := hu.exists_right_inv
    apply hn
    apply max_integral B hb
    refine ⟨p.reverse * C a,?_,?_⟩
    · rw [Monic,leadingCoeff_mul,leadingCoeff_C,reverse_leadingCoeff,
        trailingCoeff,natTrailingDegree_eq_zero.mpr (Or.inr hc),coeff_zero_eq_eval_zero]
      exact ha
    · letI : Invertible x := invertibleOfNonzero hz
      have he := (eval₂_reverse_eq_zero_iff (algebraMap B.toSubring ℝ) x p).mpr
        (by rw [← aeval_def]; exact hzero)
      rw [invOf_eq_inv] at he
      rw [eval₂_mul,he,zero_mul]
  let P := Ideal.map t.rangeRestrict J
  have hP : P.IsPrime := Ideal.map_isPrime_of_surjective t.rangeRestrict_surjective hk
  have he : Ideal.comap t.rangeRestrict P = J := by
    unfold P
    rw [Ideal.comap_map_of_surjective _ t.rangeRestrict_surjective]
    exact sup_eq_left.mpr hk
  have hp : Ideal.comap (algebraMap B.toSubring t.range) P = maximalIdeal B.toSubring := by
    ext a
    have hh : t.rangeRestrict (C a) = algebraMap B.toSubring t.range a := by
      exact t.rangeRestrict.commutes a
    rw [Ideal.mem_comap,← hh,← Ideal.mem_comap,he]
    change eval 0 (C a) ∈ maximalIdeal B.toSubring ↔ _
    rw [eval_C]
  apply hx
  apply max_contains B hb t.range P hp
  exact ⟨X,aeval_X _⟩

/-- The center on the original subring is exactly the prescribed prime. -/
theorem exists_valuation_over (A : Subring ℝ) (I : Ideal A) [I.IsPrime] :
    ∃ R : ValuationSubring ℝ, ∃ h : A ≤ R.toSubring,
      Ideal.comap (Subring.inclusion h) (maximalIdeal R) = I := by
  obtain ⟨B,hB,hmax⟩ := zorn_le_nonempty₀ Set.univ
    (fun C _ hc x hx => by
      obtain ⟨U,hu⟩ := upperLocal C hc ⟨x,hx⟩
      exact ⟨U,Set.mem_univ _,fun _ hz => hu hz⟩)
    (LocalSubring.ofPrime A I) (Set.mem_univ _)
  have hbm : IsMax B := fun _ he => hmax.2 (Set.mem_univ _) he
  let R : ValuationSubring ℝ := ⟨B.toSubring,fun x => or_iff_not_imp_left.mpr (max_inv B hbm x)⟩
  obtain ⟨hl,hi⟩ := LocalSubring.le_def.mp hB
  refine ⟨R,(LocalSubring.le_ofPrime A I).trans hl,?_⟩
  ext a
  rw [← prime_pull A I a]
  exact not_congr (isUnit_map_iff (Subring.inclusion hl)
    (Subring.inclusion (LocalSubring.le_ofPrime A I) a))

open ProjectiveMomentLifting.Orbit ProjectiveMomentLifting.Curves

abbrev ClosedResidue (R : ValuationSubring ℝ) := AlgebraicClosure (ResidueField R)

def closedMap (R : ValuationSubring ℝ) : R →+* ClosedResidue R :=
  (algebraMap (ResidueField R) (ClosedResidue R)).comp (residue R)

theorem closedMap_isLocal (R : ValuationSubring ℝ) : IsLocalHom (closedMap R) := by
  constructor
  intro a ha
  apply isUnit_of_map_unit (residue R) a
  apply isUnit_iff_ne_zero.mpr
  intro he
  apply ha.ne_zero
  rw [closedMap,RingHom.comp_apply,he,map_zero]

/-- Passing to the algebraic closure of the residue field preserves all
congruences with natural numbers, simultaneously, in characteristic p. -/
theorem exists_residue_specialization {p : ℕ} [Fact p.Prime] (S : Subring ℝ)
    (φ : S →+* ZMod p) :
    ∃ R : ValuationSubring ℝ, ∃ h : S ≤ R.toSubring,
      IsLocalHom (closedMap R) ∧ CharP (ClosedResidue R) p ∧
      ∀ a : S, ∀ n : ℕ, φ a = n → closedMap R (Subring.inclusion h a) = n := by
  letI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨R,h,he⟩ := exists_valuation_over S (RingHom.ker φ)
  have hh (a : S) (n : ℕ) (e : φ a = n) :
      closedMap R (Subring.inclusion h a) = n := by
    have hm : a - n ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub,map_natCast,e,sub_self]
    rw [← he,Ideal.mem_comap,← residue_eq_zero_iff] at hm
    have eq : closedMap R (Subring.inclusion h (a - n)) = 0 := by
      let g := algebraMap (ResidueField R) (ClosedResidue R)
      exact (congrArg g hm).trans (map_zero g)
    rw [map_sub,map_natCast,map_sub,map_natCast,sub_eq_zero] at eq
    exact eq
  refine ⟨R,h,closedMap_isLocal R,?_,hh⟩
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : Nat.Prime p)).mpr
  have hp := hh 0 p (by rw [map_zero,CharP.cast_eq_zero (ZMod p) p])
  rw [map_zero,map_zero] at hp
  exact hp.symm

/-- The three root images suffice. Neither the inverses used by the seeds
nor square roots of later orbit elements need belong to the input subring. -/
theorem exists_place_of_roots {c : Params} (a : Arithmetic c)
    (S : Subring ℝ) (φ : S →+* ZMod c.p)
    (hr : Real.sqrt 3 ∈ S) (hs : Real.sqrt 33 ∈ S) (ht : 2*rho ∈ S)
    (er : φ ⟨Real.sqrt 3,hr⟩ = (c.r : ZMod c.p))
    (es : φ ⟨Real.sqrt 33,hs⟩ = (c.s : ZMod c.p))
    (et : φ ⟨2*rho,ht⟩ = 2*(c.t : ZMod c.p)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F c.p), Nonempty (Place c F) := by
  letI : Fact c.p.Prime := ⟨a.prime⟩
  obtain ⟨R,h,hl,hp,e⟩ := exists_residue_specialization S φ
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ClosedResidue R) (show 0 < 2 by decide)
  refine ⟨ClosedResidue R,inferInstance,hp,⟨Place.fromRoots R (closedMap R) d hd a
    (h hr) (h hs) (h ht) ?_ ?_ ?_⟩⟩
  · rw [residueEval_mem R _ (h hr)]
    exact e _ _ er
  · rw [residueEval_mem R _ (h hs)]
    exact e _ _ es
  · rw [residueEval_mem R _ (h ht)]
    have he := e ⟨2*rho,ht⟩ (2*c.t) (by rw [Nat.cast_mul,Nat.cast_ofNat,et])
    rw [Nat.cast_mul,Nat.cast_ofNat] at he
    exact he

end ProjectiveMomentLifting.Residues
