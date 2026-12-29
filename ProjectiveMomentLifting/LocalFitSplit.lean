import ProjectiveMomentLifting.LocalFitOrbit
import ProjectiveMomentLifting.LocalFitSize

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open MeasureTheory SharpDensity Positive Density Rates Module Real
open scoped InnerProductSpace Classical
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [FiniteDimensional 𝕜 E] {F : E → ℝ} {c : ℝ} {n d : ℕ}

set_option maxHeartbeats 600000 in
lemma line_test (hl : restricted 𝕜 F c d)
    (hd : 0 < finrank 𝕜 E) (hsize : n + finrank 𝕜 E ≤ d) (x : E) (hx : ‖x‖ = 1) :
    ∃ z : ℝ, ∀ t : ℝ, 0 ≤ t → n*t ≤ 1 →
      |n * F (piece 𝕜 x t) + F (piece 𝕜 x (1-n*t)) - z| ≤ 1 := by
  let j : Fin (finrank 𝕜 E) := ⟨0,hd⟩
  obtain ⟨u,hu⟩ := basis_through (𝕜 := 𝕜) (Fintype.card_fin _).symm j hx
  refine ⟨c - ∑ i ∈ Finset.univ.erase j, F (u i), ?_⟩
  intro t ht hr
  let v := Function.update (⇑u) j (piece 𝕜 x (1-n*t))
  let w : Fin n ⊕ Fin (finrank 𝕜 E) → E := Sum.elim (fun _ => piece 𝕜 x t) v
  have hs (f : E → ℝ) : ∑ i, f (w i) =
      n * f (piece 𝕜 x t) + (∑ i ∈ Finset.univ.erase j, f (u i)) +
        f (piece 𝕜 x (1-n*t)) := by
    rw [Fintype.sum_sum_type]
    change (∑ _ : Fin n, f (piece 𝕜 x t)) + (∑ i, f (v i)) = _
    rw [← Finset.sum_erase_add _ (fun i => f (v i)) (Finset.mem_univ j)]
    have hv : ∑ i ∈ Finset.univ.erase j, f (v i) = ∑ i ∈ Finset.univ.erase j, f (u i) :=
      Finset.sum_congr rfl fun i hi => by rw [show v i = u i from
        Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
    rw [hv]
    simp [v,add_assoc]
  have hw : ParsevalList 𝕜 w := by
    intro y
    rw [hs (fun a => ‖⟪a,y⟫_𝕜‖^2),piece_sq _ _ ht,piece_sq _ _ (sub_nonneg.mpr hr),
      ← u.sum_sq_norm_inner y,← Finset.sum_erase_add _ _ (Finset.mem_univ j),hu]
    ring
  have h := hl _ w hw (by simpa using hsize)
  rw [hs] at h
  convert h using 2
  ring

lemma rounding (hl : restricted 𝕜 F c d)
    (hd : 0 < finrank 𝕜 E) (hsize : n + finrank 𝕜 E ≤ d)
    (hn : 0 < n) (hz : F 0 = 0) (hb : ∀ x y, |F x - F y| ≤ 8)
    (x : E) (hx : ‖x‖ = 1) :
    |charge 𝕜 F x n| ≤ 10 ∧ ∀ t : ℝ, 0 ≤ t → n*t ≤ 1 →
      |(n:ℝ) * (F (piece 𝕜 x t) - t * charge 𝕜 F x n)| ≤ 10 := by
  obtain ⟨z,hz'⟩ := line_test hl hd hsize x hx
  have h (t s : ℝ) (ht : 0 ≤ t) (ht' : n*t ≤ 1) (hs : 0 ≤ s) (hs' : n*s ≤ 1) :
      |n * F (piece 𝕜 x t) - n * F (piece 𝕜 x s)| ≤ 10 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hz' t ht ht')
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hz' s hs hs')
    obtain ⟨h₅,h₆⟩ := abs_le.mp (hb (piece 𝕜 x (1-n*t)) (piece 𝕜 x (1-n*s)))
    rw [abs_le]
    constructor <;> linarith
  have h0 (t : ℝ) (ht : 0 ≤ t) (ht' : n*t ≤ 1) : |n * F (piece 𝕜 x t)| ≤ 10 := by
    simpa [piece,hz] using h t 0 ht ht' le_rfl (by simp)
  have h1 : (n:ℝ) * (1/n) ≤ 1 := by rw [mul_one_div,div_self (by positivity)]
  refine ⟨h0 _ (by positivity) h1,?_⟩
  intro t ht ht'
  have ha := abs_le.mp (h0 t ht ht')
  have hc := abs_le.mp (h t _ ht ht' (by positivity) h1)
  have hp := sub_nonneg.mpr ht'
  have hq := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht
  unfold charge
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 hp, mul_le_mul_of_nonneg_left hc.1 hq]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 hp, mul_le_mul_of_nonneg_left hc.2 hq]

set_option maxHeartbeats 800000 in
lemma rounded_budget [Fintype ι] (hl : restricted 𝕜 F c d)
    (hm : 0 < finrank 𝕜 E) (hsize : n*finrank 𝕜 E + (2*(finrank 𝕜 E)^2+2) ≤ d)
    (hn' : 0 < n) (hz : F 0 = 0) (hb : ∀ x y, |F x - F y| ≤ 8)
    {δ : ℝ} (he : 10 * (2*(finrank 𝕜 E:ℝ)^2+2) ≤ δ*n)
    (hi : Fintype.card ι ≤ 2*(finrank 𝕜 E)^2+2)
    (x : ι → E) (p : ι → ℝ) (hx : ∀ i, ‖x i‖ = 1) (hp : ∀ i, 0 ≤ p i)
    (hr : resolution 𝕜 x p) :
    ∑ i, p i * charge 𝕜 F (x i) n ≤ c + 1 + δ := by
  have hdim : n + finrank 𝕜 E ≤ d := by nlinarith
  have hmass := resolution_mass x p hx hr
  let r := fun i => rounded (p i) n
  have hcard : (∑ i, r i) ≤ n * finrank 𝕜 E := by
    have h : (∑ i, (r i:ℝ)) ≤ (n:ℝ) * finrank 𝕜 E := by
      rw [← hmass,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp i))
    exact_mod_cast h
  have hc : Fintype.card (Σ i, Option (Fin (r i))) ≤ d := by
    simp only [Fintype.card_sigma,Fintype.card_option,Fintype.card_fin,Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  let d := fun i => p i - (r i : ℝ) / n
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (round_le (hp i) hn')
  let w := fun a : (Σ i, Option (Fin (r i))) =>
    Option.elim a.2 (piece 𝕜 (x a.1) (d a.1)) (fun _ => piece 𝕜 (x a.1) (1 / (n : ℝ)))
  have hw : ParsevalList 𝕜 w := by
    intro y
    rw [Fintype.sum_sigma, ← hr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option]
    simp only [w, Option.elim, piece_sq _ _ (hd i),
      piece_sq _ _ (by positivity : 0 ≤ 1 / (n : ℝ)), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold d
    ring
  have hu := (abs_le.mp (hl _ w hw hc)).2
  rw [Fintype.sum_sigma] at hu
  have hn : 0 < (n:ℝ) := by positivity
  have hstep (i : ι) : p i * charge 𝕜 F (x i) n ≤
      (∑ a : Option (Fin (r i)), F (w ⟨i,a⟩)) + 10/n := by
    have hdi : (n:ℝ) * d i ≤ 1 := by
      unfold d
      rw [mul_sub,mul_div_cancel₀ _ hn.ne']
      exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
    have h := (abs_le.mp ((rounding hl hm hdim hn' hz hb (x i) (hx i)).2 (d i) (hd i) hdi)).1
    have eq : n * (d i * charge 𝕜 F (x i) n) =
        n * (p i * charge 𝕜 F (x i) n) - n * ((r i:ℝ) * F (piece 𝕜 (x i) (1 / n))) := by
      unfold d charge
      field_simp
      ring
    rw [mul_sub,eq] at h
    rw [Fintype.sum_option]
    simp only [w, Option.elim, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_mul_le_mul_left _ hn
    rw [mul_add,mul_div_cancel₀ _ hn.ne']
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstep i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have he' : (Fintype.card ι:ℝ) * (10/n) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hn, mul_comm _ (10:ℝ)]
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by norm_num)) he
  linarith

lemma full_budget (hl : restricted 𝕜 F c d)
    (hm : 0 < finrank 𝕜 E) (hsize : n*finrank 𝕜 E + (2*(finrank 𝕜 E)^2+2) ≤ d)
    (hn : 0 < n) (hz : F 0 = 0) (hb : ∀ x y, |F x - F y| ≤ 8)
    {δ : ℝ} (he : 10 * (2*(finrank 𝕜 E:ℝ)^2+2) ≤ δ*n) :
    budget 𝕜 (fun x => charge 𝕜 F x n + 11) (c+1+δ+(finrank 𝕜 E:ℝ)*11) := by
  intro ι _ x p hx hp hr
  obtain ⟨k,v,w,hk,hv,hw,hr',heq⟩ := reduce_resolution (fun y => charge 𝕜 F y n) x p hm hx hp hr
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul, resolution_mass x p hx hr, ← heq]
  exact add_le_add_right (rounded_budget (ι := Fin k) hl hm hsize hn hz hb he (by simpa using hk) v w hv hw hr') _

end ProjectiveMomentLifting.LocalFit
