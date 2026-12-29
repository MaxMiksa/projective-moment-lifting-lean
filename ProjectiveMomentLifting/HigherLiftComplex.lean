import ProjectiveMomentLifting.HigherLiftAngular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Orthogonality of distinct phase powers in a circular distribution. -/
noncomputable section
namespace ProjectiveMomentLifting.HigherLift
open MeasureTheory HighOrder Finset
open scoped ComplexConjugate

theorem opposite {m n : ℕ} (h : m ≠ n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c^m = -(c^n) := by
  have aux (k l : ℕ) (hk : k < l) : ∃ c : ℂ, ‖c‖ = 1 ∧ c^l = -(c^k) := by
    let d := l-k
    have hd : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by unfold d;omega)
    let c := Complex.exp (((Real.pi:ℂ)/d)*Complex.I)
    have hc : ‖c‖ = 1 := by
      unfold c
      rw [← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.norm_exp_ofReal_mul_I]
    have he : c^d = -1 := by
      unfold c
      rw [← Complex.exp_nat_mul,← mul_assoc,mul_div_cancel₀ _ hd,Complex.exp_pi_mul_I]
    refine ⟨c,hc,?_⟩
    rw [show l = k+d by unfold d;omega,pow_add,he,mul_neg_one]
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨c,hc,he⟩ := aux m n h
    exact ⟨c,hc,by rw [he,neg_neg]⟩
  exact aux n m h

def term (A : ℂ) (i k : ℕ) (z : ℂ) := A^k * z^(i-k) * (i.choose k : ℂ)

theorem term_phase (A z c : ℂ) (i k : ℕ) : term A i k (c*z) = c^(i-k)*term A i k z := by
  rw [term,term,mul_pow]
  ring

theorem expand_power (A z : ℂ) (i : ℕ) :
    (‖A+z‖^2)^i = ∑ k ∈ range (i+1), ∑ l ∈ range (i+1),
      (term A i k z * conj (term A i l z)).re := by
  have he : (A+z)^i = ∑ k ∈ range (i+1), term A i k z := by rw [add_pow];rfl
  have e : (‖A+z‖^2)^i = ((A+z)^i * conj ((A+z)^i)).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,norm_pow]
    ring
  simp_rw [e,he,map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]

theorem term_norm (A z : ℂ) (i k : ℕ) :
    (term A i k z * conj (term A i k z)).re =
      ((i.choose k : ℝ)^2 * (‖A‖^2)^k) * (‖z‖^2)^(i-k) := by
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [term,norm_mul,norm_pow,Complex.norm_natCast]
  ring

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : ℂ) (Z : Ω → ℂ)

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure ν] in
theorem off_diagonal (h : ∀ c : ℂ, ‖c‖ = 1 → ∀ g : ℂ → ℝ,
      (∫ ω, g (c * Z ω) ∂ν) = ∫ ω, g (Z ω) ∂ν)
    {i k l : ℕ} (hk : k ≤ i) (hl : l ≤ i) (hkl : k ≠ l) :
    (∫ ω, (term A i k (Z ω) * conj (term A i l (Z ω))).re ∂ν) = 0 := by
  obtain ⟨c,hc,he⟩ := opposite (show i-k ≠ i-l by omega)
  have hp : c^(i-l) * conj (c^(i-l)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hc,one_pow,one_pow,Complex.ofReal_one]
  have eq (z : ℂ) : term A i k (c*z) * conj (term A i l (c*z)) =
      -(term A i k z * conj (term A i l z)) := by
    rw [term_phase,term_phase,map_mul,he]
    linear_combination -(term A i k z * conj (term A i l z)) * hp
  have hv := h c hc (fun z => (term A i k z * conj (term A i l z)).re)
  simp_rw [eq,Complex.neg_re,integral_neg] at hv
  linarith

theorem complex_circular (p : Plan) (hn : p.n = 1) : Circular ℂ p := by
  intro Ω _ _ _ _ ν _ A Z hZ h i _ _
  have hi (k l : ℕ) : Integrable (fun x => (term A i k (Z x) * conj (term A i l (Z x))).re) ν := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    have ht (n : ℕ) : Continuous (fun x => term A i n (Z x)) := by unfold term; fun_prop
    exact Complex.continuous_re.comp ((ht k).mul (Complex.continuous_conj.comp (ht l)))
  simp_rw [expand_power]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hi k l))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_finset_sum _ (fun l _ => hi k l),sum_eq_single_of_mem k hk]
  · simp_rw [term_norm,integral_const_mul,multiplicity,hn]
    norm_num
  · intro l hl hne
    exact off_diagonal ν A Z h (Nat.le_of_lt_succ (mem_range.mp hk))
      (Nat.le_of_lt_succ (mem_range.mp hl)) hne.symm

end ProjectiveMomentLifting.HigherLift
