import ProjectiveMomentLifting.OrbitLaw

/-! Simultaneous switches on disjoint pairs of columns. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneBudget
open MeasureTheory Haar
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {m r : ℕ}

abbrev Index (m r : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin r
def left (i : Fin m) : Index m r := .inl (.inl i)
def rightCol (i : Fin m) : Index m r := .inl (.inr i)

def switched (q : 𝕜) (b : Index m r → E) (s : Fin m → Bool) : Index m r → E
  | .inl (.inl i) => if s i then q • (b (left i) + b (rightCol i)) else b (left i)
  | .inl (.inr i) => if s i then q • (b (left i) - b (rightCol i)) else b (rightCol i)
  | .inr i => b (.inr i)

theorem orthogonal {q : 𝕜} (hq : conj q * q * 2 = 1)
    {b : Index m r → E} (hb : Orthonormal 𝕜 b) (s : Fin m → Bool) :
    Orthonormal 𝕜 (switched q b s) := by
  rw [orthonormal_iff_ite] at hb ⊢
  intro i j
  have he : conj q * (q * (1 + 1)) = 1 := by rw [← mul_assoc,one_add_one_eq_two,hq]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  all_goals
    simp only [switched,left,rightCol,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      ↓reduceIte]
    try split_ifs
    all_goals
      simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right,hb,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
        ↓reduceIte]
      try split_ifs
      all_goals subst_vars
      all_goals first | contradiction | simp [he,show conj q * (q * 2) = 1 by rw [← mul_assoc,hq]]
      all_goals first | grind | (ring_nf at hq ⊢; exact hq)

def defect (q : 𝕜) (f : E → ℝ) (x y : E) :=
  f x + f y - (f (q • (x+y)) + f (q • (x-y)))

theorem simultaneous {q : 𝕜} (hq : conj q * q * 2 = 1)
    {b : Index m r → E} (hb : Orthonormal 𝕜 b) {f : E → ℝ} {B : ℝ}
    (h : ∀ v : Index m r → E, Orthonormal 𝕜 v → |∑ i, f (v i)| ≤ B) :
    ∑ i, |defect q f (b (left i)) (b (rightCol i))| ≤ 2 * B := by
  let A (i : Fin m) := f (b (left i)) + f (b (rightCol i))
  let D (i : Fin m) := f (q • (b (left i)+b (rightCol i))) +
    f (q • (b (left i)-b (rightCol i)))
  have bound (s : Fin m → Bool) :
      |(∑ i, if s i then D i else A i) + ∑ j : Fin r, f (b (.inr j))| ≤ B := by
    have hh := h _ (orthogonal hq hb s)
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_add_distrib] at hh
    have he (i : Fin m) : f (switched q b s (.inl (.inl i))) +
        f (switched q b s (.inl (.inr i))) = if s i then D i else A i := by
      cases h' : s i <;> simp [switched,A,D,h']
    simp_rw [he] at hh
    exact hh
  have hp := (abs_le.mp (bound (fun i => decide (A i < D i)))).2
  have hn := (abs_le.mp (bound (fun i => decide (A i ≥ D i)))).1
  have he (i : Fin m) : |defect q f (b (left i)) (b (rightCol i))| =
      (if decide (A i < D i) then D i else A i) -
      (if decide (A i ≥ D i) then D i else A i) := by
    change |A i - D i| = _
    by_cases hi : A i < D i
    · simp [hi,not_le.mpr hi,abs_of_neg (sub_neg.mpr hi)]
    · simp [hi,le_of_not_gt hi,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hi))]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  linarith

end ProjectiveMomentLifting.PlaneBudget
