import ProjectiveMomentLifting.OddGram

/-!
# A square integral certificate for signed mixtures

Positive and negative parts use separate lists. Only the two
diagonal blocks require rounding allowances. A scalar square
inequality then bounds the pairing against any bounded test.
-/

noncomputable section
namespace ProjectiveMomentLifting.Odd
open MeasureTheory Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def value : Cloud → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | p::l, f => p.1*avg p.2 f + value l f

theorem value_eq (l : Cloud) {f : ℝ → ℝ} (h : Bdd f) :
    value l f = ∫ t, mix l t*f t ∂μ := by
  induction l with
  | nil => simp [value,mix]
  | cons p l ih =>
    simp only [value,mix,add_mul]
    rw [integral_add ((atom_bdd p).mul h).int ((mix_bdd l).mul h).int,
      ih,avg_eq,← integral_const_mul]
    simp only [mul_assoc]

def Small (p n : Cloud) (e : ℕ) : Prop :=
  gram p p + p.length*p.length + gram n n + n.length*n.length ≤ 2*gram p n + e*e

theorem energy {p n : Cloud} {e : ℕ} (h : Small p n e) :
    (∫ t, (mix p t-mix n t)*(mix p t-mix n t) ∂μ) ≤ (e:ℝ)*e := by
  have a := mix_bdd p
  have b := mix_bdd n
  have h' : (gram p p:ℝ) + p.length*p.length + gram n n + n.length*n.length ≤
      2*gram p n + (e:ℝ)*e := by exact_mod_cast (show _ ≤ _ from h)
  simp_rw [show ∀ x y : ℝ, (x-y)*(x-y) = x*x + y*y - 2*(x*y) by intros; ring]
  rw [integral_sub (show Integrable (fun t => mix p t*mix p t+mix n t*mix n t) μ from
      (a.mul a).int.add (b.mul b).int) ((a.mul b).int.const_mul _),
    integral_add (a.mul a).int (b.mul b).int,integral_const_mul]
  linarith [gram_bound p p,gram_bound n n,gram_bound p n]

theorem residual {p n : Cloud} {e : ℕ} (he : 0 < e) (h : Small p n e)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    |value p f - value n f| ≤ (e:ℝ)*C := by
  have hC := (abs_nonneg _).trans (hc 0)
  have hf : Bdd f := ⟨hm,C,Filter.Eventually.of_forall hc⟩
  rw [value_eq p hf,value_eq n hf,← integral_sub ((mix_bdd p).mul hf).int
    ((mix_bdd n).mul hf).int]
  simp_rw [← sub_mul]
  let g := fun t => mix p t-mix n t
  have hg : Bdd g := (mix_bdd p).sub (mix_bdd n)
  have e' : (0:ℝ) < e := by exact_mod_cast he
  have u : (∫ t, |g t| ∂μ) ≤ e := by
    have k := integral_mono (((hg.int.abs).const_mul (2*(e:ℝ))))
      ((hg.mul hg).int.add (integrable_const ((e:ℝ)*e))) (by
        intro t
        change 2*(e:ℝ)*|g t| ≤ g t*g t + (e:ℝ)*e
        nlinarith [sq_nonneg (|g t|-(e:ℝ)),sq_abs (g t)])
    simp only [Pi.add_apply] at k
    rw [integral_const_mul,integral_add (hg.mul hg).int (integrable_const _)] at k
    simp [integral_const,Measure.real] at k
    have z : (∫ t, g t*g t ∂μ) ≤ (e:ℝ)*e := energy h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(e:ℝ))
    linarith
  apply (abs_integral_le_integral_abs).trans
  apply le_trans (integral_mono (hg.mul hf).int.abs (hg.int.abs.mul_const C) ?_)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right u hC
  · intro t
    change |g t*f t| ≤ |g t| * C
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)

end ProjectiveMomentLifting.Odd
