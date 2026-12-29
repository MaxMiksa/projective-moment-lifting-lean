import ProjectiveMomentLifting.OrthoRows
import ProjectiveMomentLifting.OrthoLaw

open scoped ComplexConjugate
namespace ProjectiveMomentLifting.OrthoLaw
open Quotient OrthoRows

variable {K : Type*} [RCLike K] {d : ℕ} {a : ℝ}

private def hits (K : Type*) [RCLike K] (d : ℕ) (a : ℝ) : Set (Square K d) :=
  Set.range (fun i => P (w K d a i))

private theorem hits_unique (hd : 3 ≤ d) (ha : 0 ≤ a) (ha' : a < 1)
    {M : Square K d} (hm : Quotient.Basis M) {i j : Fin d}
    (hi : P (M i) ∈ hits K d a) (hj : P (M j) ∈ hits K d a) : i = j := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  dsimp only at hu hv
  by_contra hij
  have hgram : ∑ k, M i k * conj (M j k) = 0 := (hm.2 i j).trans (if_neg hij)
  have hz : ∑ k, P (w K d a u) k i * P (w K d a v) i k = 0 := by
    rw [hu,hv]
    calc
      _ = (∑ k, M i k * conj (M j k)) * (conj (M i i) * M j i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by unfold P; ring
      _ = 0 := by rw [hgram,zero_mul]
  have hp : 0 < ∑ k, RCLike.re (P (w K d a u) k i * P (w K d a v) i k) := by
    apply Finset.sum_pos _ ⟨i,Finset.mem_univ i⟩
    intro k _
    obtain ⟨b,hb,hbk⟩ := w_pos K hd ha ha' u k
    obtain ⟨c,hc,hci⟩ := w_pos K hd ha ha' u i
    obtain ⟨r,hr,hri⟩ := w_pos K hd ha ha' v i
    obtain ⟨s,hs,hsk⟩ := w_pos K hd ha ha' v k
    unfold P
    rw [hbk,hci,hri,hsk,RCLike.conj_ofReal,RCLike.conj_ofReal,
      ← RCLike.ofReal_mul,← RCLike.ofReal_mul,← RCLike.ofReal_mul,RCLike.ofReal_re]
    positivity
  rw [← map_sum,hz,map_zero] at hp
  exact lt_irrefl _ hp

private theorem coordinate_miss (hd : 3 ≤ d) (ha : 0 ≤ a) (ha' : a < 1)
    (i : Fin d) : P (e K d i) ∉ hits K d a := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  rintro ⟨u,hu⟩
  have h := congrFun (congrFun hu j) j
  obtain ⟨r,hr,hj'⟩ := w_pos K hd ha ha' u j
  have hn : (r : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  simp [P,hj',e,row,Ne.symm hj,hn] at h

/-- A finite Borel detector on projectors. Every basis has zero or one hit. -/
theorem detector (K : Type*) [RCLike K] {d : ℕ} (hd : 3 ≤ d) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ F : Square K d → ℝ, Measurable F ∧ (∀ z, |F z| ≤ 3) ∧
      (∀ M : Square K d, Quotient.Basis M → |∑ i, F (P (M i))| ≤ 1) ∧
      (∀ i, F (P (w K d a i)) = 2 - 1 / (d : ℝ)) ∧
      (∀ i, F (P (e K d i)) = -1 / (d : ℝ)) ∧
      (∀ z, -1 / (d : ℝ) ≤ F z) := by
  classical
  let S := hits K d a
  let g : Square K d → ℝ := S.indicator (fun _ => 2)
  letI : MeasurableSingletonClass K := inferInstance
  letI : MeasurableSingletonClass (Vec K d) := Pi.instMeasurableSingletonClass
  letI : MeasurableSingletonClass (Square K d) := Pi.instMeasurableSingletonClass
  have hm : MeasurableSet S := (show S.Finite from Set.finite_range (fun i => P (w K d a i))).measurableSet
  have hg : Measurable g := measurable_const.indicator hm
  have pos : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : 0 < (d : ℝ) := by linarith
  have hi : 1 / (d : ℝ) ≤ 1 := (div_le_iff₀ hd0).mpr (by linarith)
  have hj : 0 ≤ 1 / (d : ℝ) := by positivity
  have cases_g (z : Square K d) : g z = 0 ∨ g z = 2 := by
    by_cases hz : z ∈ S
    · exact Or.inr (Set.indicator_of_mem hz _)
    · exact Or.inl (Set.indicator_of_not_mem hz _)
  refine ⟨fun z => g z - 1 / (d : ℝ),hg.sub measurable_const,?_,?_,?_,?_,?_⟩
  · intro z
    rw [abs_le]
    rcases cases_g z with h | h <;> constructor <;> linarith
  · intro M hM
    have hsum : ∑ _i : Fin d, 1 / (d : ℝ) = 1 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [Finset.sum_sub_distrib,hsum]
    by_cases hex : ∃ i, P (M i) ∈ S
    · obtain ⟨i,hi'⟩ := hex
      have hit : g (P (M i)) = 2 := Set.indicator_of_mem hi' _
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hit]
      · norm_num
      · intro j _ hji
        exact Set.indicator_of_not_mem
          (fun hj' => hji (hits_unique hd ha ha' hM hj' hi')) _
    · have miss (i : Fin d) : g (P (M i)) = 0 :=
        Set.indicator_of_not_mem (fun hi' => hex ⟨i,hi'⟩) _
      simp [miss]
  · intro i
    have h : P (w K d a i) ∈ S := ⟨i,rfl⟩
    dsimp only
    rw [show g (P (w K d a i)) = 2 from Set.indicator_of_mem h _]
  · intro i
    have h : P (e K d i) ∉ S := coordinate_miss hd ha ha' i
    dsimp only
    rw [show g (P (e K d i)) = 0 from Set.indicator_of_not_mem h _,zero_sub,neg_div]
  · intro z
    rw [neg_div]
    rcases cases_g z with h | h <;> linarith

end ProjectiveMomentLifting.OrthoLaw
