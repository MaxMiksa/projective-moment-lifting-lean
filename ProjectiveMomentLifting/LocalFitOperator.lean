import ProjectiveMomentLifting.LocalFitSplit
import ProjectiveMomentLifting.LocalFitSupport

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open MeasureTheory SharpDensity Positive Density Rates Module Real
open scoped InnerProductSpace Classical
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [FiniteDimensional 𝕜 E] [CompleteSpace E]

/-- The shift by eleven makes the rounded charge strictly positive.
Subtract it on the entire basis before comparing with the mixed test;
the total error is independent of the cardinality of the chosen subset. -/
lemma operator_fit {F : E → ℝ} {c : ℝ} {d N : ℕ}
    (hl : restricted 𝕜 F c d) (hm : 0 < finrank 𝕜 E) (hd : finrank 𝕜 E ≤ rankCap N)
    (ha : admissible d N) (hz : F 0 = 0) (hb : ∀ x y, |F x - F y| ≤ 8) :
    ∃ T : E →L[𝕜] E, T.IsPositive ∧
      ∀ (u : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (s : Finset (Fin (finrank 𝕜 E))),
        |∑ i ∈ s, (F (u i) - (q T (u i) - 11))| ≤ 2 + slack d N := by
  obtain ⟨n,hn,hs,he⟩ := size ha hd
  have hdim : n + finrank 𝕜 E ≤ d := by nlinarith
  have hbudget := full_budget hl hm hs hn hz hb he
  have hg (x : E) (hx : ‖x‖ = 1) : 1 ≤ charge 𝕜 F x n + 11 := by
    linarith [(abs_le.mp (rounding hl hm hdim hn hz hb x hx).1).1]
  have hpos : 0 < c+1+slack d N+(finrank 𝕜 E:ℝ)*11 := by
    let b := stdOrthonormalBasis 𝕜 E
    have h := hbudget _ b (fun _ => 1) b.norm_eq_one (fun _ => zero_le_one)
      (fun y => by simpa using b.sum_sq_norm_inner y)
    simp only [one_mul] at h
    apply lt_of_lt_of_le _ h
    haveI : Nonempty (Fin (finrank 𝕜 E)) := ⟨⟨0,hm⟩⟩
    exact Finset.sum_pos (fun i _ => zero_lt_one.trans_le (hg _ (b.norm_eq_one i)))
      Finset.univ_nonempty
  obtain ⟨T,hT,ht,hq⟩ := support_all (fun x hx => zero_le_one.trans (hg x hx)) hbudget hpos
  refine ⟨T,hT,?_⟩
  intro u s
  have htr : ∑ i, (q T (u i) - 11) ≤ c+1+slack d N := by
    rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith [ht _ u u.orthonormal]
  have hdom (s : Finset (Fin (finrank 𝕜 E))) :
      (∑ i ∈ s, charge 𝕜 F (u i) n) ≤ ∑ i ∈ s, (q T (u i) - 11) :=
    Finset.sum_le_sum fun i _ => le_sub_iff_add_le.mpr (hq _ (u.norm_eq_one i))
  have hc : n * finrank 𝕜 E ≤ d := by omega
  have hmixed := abs_le.mp (mixed hl hn hc u s)
  have hall : |(∑ i, charge 𝕜 F (u i) n) - c| ≤ 1 := by simpa using mixed hl hn hc u ∅
  rw [← Finset.sum_add_sum_compl s] at hall htr
  rw [Finset.sum_sub_distrib,abs_le]
  have hδ : 0 ≤ slack d N := by unfold slack; positivity
  constructor
  · linarith only [htr, hdom sᶜ, hmixed.1]
  · linarith only [hδ, hdom s, hmixed.2, (abs_le.mp hall).1]

lemma eigen_fit {F : E → ℝ} {c : ℝ} {d N : ℕ}
    (hl : restricted 𝕜 F c d) (hm : 0 < finrank 𝕜 E) (hd : finrank 𝕜 E ≤ rankCap N)
    (ha : admissible d N) (hz : F 0 = 0) (hb : ∀ x y, |F x - F y| ≤ 8) (a : ℝ) :
    ∃ (u : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (p : Fin (finrank 𝕜 E) → ℝ),
      (∀ s : Finset (Fin (finrank 𝕜 E)),
        |∑ i ∈ s, (F (u i) + a - p i)| ≤ 2 + slack d N) ∧
      ∀ x : E, ‖x‖ = 1 → |F x + a - ∑ i, p i * ‖⟪u i,x⟫_𝕜‖^2| ≤ 2 + slack d N := by
  obtain ⟨T,hT,h⟩ := operator_fit hl hm hd ha hz hb
  obtain ⟨u,hu⟩ := spectral_diagonal (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT.1)
  refine ⟨u, fun i => q T (u i) + (a-11), ?_, ?_⟩
  · intro s
    convert h u s using 2
    apply Finset.sum_congr rfl
    intro i _
    ring
  intro x hx
  let j : Fin (finrank 𝕜 E) := ⟨0,hm⟩
  obtain ⟨v,hv⟩ := basis_through (𝕜 := 𝕜) (Fintype.card_fin _).symm j hx
  have hsingle : |F x - (q T x - 11)| ≤ 2 + slack d N := by simpa [hv] using h v {j}
  have hq : ∑ i, q T (u i) * ‖⟪u i,x⟫_𝕜‖^2 = q T x := by
    change ∑ i, quad T (u i) * ‖⟪u i,x⟫_𝕜‖^2 = quad T x
    rw [← quad_diagonal, ← hu]
  simp only [add_mul,Finset.sum_add_distrib,hq,← Finset.mul_sum,u.sum_sq_norm_inner,hx,one_pow]
  convert hsingle using 2
  ring

end ProjectiveMomentLifting.LocalFit
