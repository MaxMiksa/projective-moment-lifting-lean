import ProjectiveMomentLifting.Empirical
import ProjectiveMomentLifting.Positive


noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open Finset Real Rates Positive
open scoped InnerProductSpace Classical

variable {ι : Type*} {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

def SmallTrace (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (h : E → ℝ) (M : ℕ) :=
  ∀ (k : ℕ), k ≤ M → ∀ x : Fin k → E, Orthonormal 𝕜 x →
    |∑ i, h (x i)| ≤ 150 * √(k:ℝ)

def harmonic (n : ℕ) := ∑ i ∈ range n, ((i:ℝ)+1)⁻¹

lemma harmonic_le_one_add_log (n : ℕ) : harmonic n ≤ 1 + log (n:ℝ) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [harmonic]
    have hp : (0:ℝ) < n := by positivity
    have h := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [log_div hp.ne' (by positivity), show (n:ℝ)/(n+1) = 1 - ((n:ℝ)+1)⁻¹ by
      field_simp] at h
    unfold harmonic at *
    rw [sum_range_succ,Nat.cast_succ]
    linarith

lemma one_side (p : ι → ℝ) (s : Finset ι) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hb : ∀ t ⊆ s, ∑ i ∈ t, p i ≤ 153 * √(t.card:ℝ)) :
    ∑ i ∈ s, p i ^ 2 ≤ 153^2 * (harmonic s.card : ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [harmonic]
    obtain ⟨i,hi,hmin⟩ := exists_min_image s p hs
    have hx : (s.card:ℝ) * p i ≤ 153 * √(s.card:ℝ) := by
      simpa using (sum_le_sum hmin).trans (hb s (Subset.refl _))
    have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    have hy := pow_le_pow_left₀ (mul_nonneg hc.le (hp _ hi)) hx 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hc.le] at hy
    have hz : p i ^ 2 ≤ 153^2 * (s.card:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc]
      apply le_of_mul_le_mul_left _ hc
      nlinarith only [hy]
    have ht := ih (s.erase i) (erase_ssubset hi) (fun j hj => hp j (mem_of_mem_erase hj))
      (fun t h => hb t (h.trans (erase_subset _ _)))
    have he : (s.erase i).card + 1 = s.card := by rw [card_erase_add_one hi]
    have he' : (harmonic s.card : ℝ) = harmonic (s.erase i).card + (s.card:ℝ)⁻¹ := by
      rw [← he, harmonic, sum_range_succ, harmonic]
      simp
    rw [← sum_erase_add _ _ hi, he']
    linarith

lemma spectral_bound [Fintype ι] (p : ι → ℝ) {M : ℕ} (hm : Fintype.card ι ≤ M)
    (hb : ∀ s : Finset ι, |∑ i ∈ s, p i| ≤ 153 * √(s.card:ℝ)) :
    ∑ i, p i ^ 2 ≤ 2 * 153^2 * (1 + log (M:ℝ)) := by
  have hh (s : Finset ι) : (harmonic s.card : ℝ) ≤ 1 + log (M:ℝ) := by
    apply le_trans _ (harmonic_le_one_add_log M)
    unfold harmonic
    exact sum_le_sum_of_subset_of_nonneg (range_mono (s.card_le_univ.trans hm))
      (fun _ _ _ => by positivity)
  let s := univ.filter fun i => 0 ≤ p i
  let t := univ.filter fun i => ¬ 0 ≤ p i
  have ha := one_side p s (fun i hi => (mem_filter.mp hi).2)
    (fun u _ => (abs_le.mp (hb u)).2)
  have hc := one_side (fun i => -p i) t
    (fun i hi => neg_nonneg.mpr (le_of_not_ge (mem_filter.mp hi).2))
    (fun u _ => by rw [sum_neg_distrib]; linarith [(abs_le.mp (hb u)).1])
  simp only [neg_sq] at hc
  have he : (∑ i ∈ s, p i ^ 2) + (∑ i ∈ t, p i ^ 2) = ∑ i, p i ^ 2 :=
    sum_filter_add_sum_filter_not _ _ _
  linarith [hh s, hh t]

end ProjectiveMomentLifting.LocalFit
