import ProjectiveMomentLifting.Rates
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Backwards integration of a quadratic potential. The fitting vector
may be selected separately on each sample; no measurability of the
selection, or equality of the two empirical moments, is required. -/
noncomputable section
namespace ProjectiveMomentLifting.Empirical
open MeasureTheory Rates Real
open scoped RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {P : X → E} {h : X → ℝ} {B C : ℝ}

theorem average_step (hp : ∀ x, ‖P x‖ = 1) (hi : Integrable P μ)
    (hh : Integrable h μ) (z : E) (hB : 0 ≤ B)
    (ub : ∀ x, h x ≤ C + B*‖z+P x‖^2) :
    (∫ x, h x ∂μ) ≤ C + B*(‖z+(∫ x, P x ∂μ)‖^2 + 1) := by
  let l := innerSL ℝ z
  have hi' : Integrable (fun x => l (P x)) μ := l.integrable_comp hi
  have hle : h ≤ fun x => C + B*(‖z‖^2 + 2*l (P x) + 1) := by
    intro x
    have hx := ub x
    rw [norm_add_sq_real,hp,one_pow] at hx
    exact hx
  have ha : Integrable (fun x => ‖z‖^2 + 2*l (P x)) μ := (integrable_const (μ := μ) (‖z‖^2)).add (hi'.const_mul 2)
  have hb : Integrable (fun x => ‖z‖^2 + 2*l (P x) + 1) μ := ha.add (integrable_const 1)
  have hr := integral_mono hh ((integrable_const C).add (hb.const_mul B)) hle
  simp only [Pi.add_apply] at hr
  rw [integral_add (integrable_const C) (hb.const_mul B), integral_const_mul,
    integral_add ha (integrable_const 1), integral_add (integrable_const _) (hi'.const_mul 2),
    integral_const_mul,l.integral_comp_comm hi] at hr
  simp [integral_const, Measure.real] at hr
  rw [norm_add_sq_real]
  apply hr.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  change ‖z‖^2 + 2*⟪z,∫ x, P x ∂μ⟫ + 1 ≤ _
  linarith [sq_nonneg ‖∫ x, P x ∂μ‖]

def discrepancy (P : X → E) (l : List (X × X)) := (l.map fun t => P t.1 - P t.2).sum
def score (h : X → ℝ) (l : List (X × X)) := (l.map fun t => h t.1 - h t.2).sum

theorem paired_step (hp : ∀ x, ‖P x‖ = 1) (hi : Integrable P μ) (hj : Integrable P ν)
    (he : (∫ x, P x ∂μ) = ∫ x, P x ∂ν) (hf : Integrable h μ) (hg : Integrable h ν)
    (hB : 0 ≤ B) (z : E) (ub : ∀ x y, h x - h y ≤ C + B*‖P x - P y + z‖^2) :
    (∫ x, h x ∂μ) - (∫ y, h y ∂ν) ≤ C+B*(‖z‖^2+2) := by
  let T := ∫ x, P x ∂ν
  have aux (y : X) : -h y ≤ C+B-(∫ x, h x ∂μ) + B*‖-(z+T)+P y‖^2 := by
    have hu : ∀ x, h x ≤ C + h y + B*‖z-P y+P x‖^2 := by
      intro x
      rw [show z-P y+P x = P x-P y+z by abel]
      linarith [ub x y]
    have hx := average_step hp hi hf (z-P y) hB hu
    rw [he] at hx
    rw [show -(z+T)+P y = -(z-P y+T) by abel,norm_neg]
    unfold T
    linarith
  have hy := average_step hp hj hg.neg (-(z+T)) hB aux
  change (∫ y, -h y ∂ν) ≤ _ at hy
  rw [integral_neg,show -(z+T)+(∫ x, P x ∂ν) = -z by change -(z+T)+T = -z; abel,norm_neg] at hy
  linarith

theorem backwards (hp : ∀ x, ‖P x‖ = 1) (hi : Integrable P μ) (hj : Integrable P ν)
    (he : (∫ x, P x ∂μ) = ∫ x, P x ∂ν) (hf : Integrable h μ) (hg : Integrable h ν)
    (hB : 0 ≤ B) (N : ℕ)
    (ub : ∀ l : List (X × X), l.length = N →
      score h l ≤ C + B*‖discrepancy P l‖^2) :
    (N:ℝ)*((∫ x, h x ∂μ) - (∫ y, h y ∂ν)) ≤ C+B*(2*N) := by
  let m := (∫ x, h x ∂μ) - (∫ y, h y ∂ν)
  have aux (k : ℕ) (l : List (X × X)) (hk : l.length + k = N) :
      score h l + k*m ≤ C+B*(‖discrepancy P l‖^2+2*k) := by
    induction k generalizing l with
    | zero => simpa using ub l (by simpa using hk)
    | succ k ih =>
      have hxy (x y : X) :
          h x - h y ≤ (C+B*(2*k)-score h l-k*m) + B*‖P x-P y+discrepancy P l‖^2 := by
        have ht := ih ((x,y)::l) (by simp only [List.length_cons]; omega)
        change h x - h y + score h l + k*m ≤ C+B*(‖P x-P y+discrepancy P l‖^2 + 2*k) at ht
        linarith
      have hstep := paired_step hp hi hj he hf hg hB _ hxy
      push_cast
      unfold m at *
      linarith
  simpa [score,discrepancy,m] using aux N [] (by simp)

omit [MeasurableSpace X] [CompleteSpace E] in
theorem sample_fit (l : List (X × X)) (w : E) (A : ℝ)
    (fit : ∀ t ∈ l, |h t.1 - ⟪w,P t.1⟫| ≤ A ∧ |h t.2 - ⟪w,P t.2⟫| ≤ A) :
    score h l ≤ 2*l.length*A + ⟪w,discrepancy P l⟫ := by
  induction l with
  | nil => simp [score,discrepancy]
  | cons t l ih =>
    obtain ⟨hx,hy⟩ := fit t (by simp)
    have hb := ih (fun u hu => fit u (by simp [hu]))
    change h t.1 - h t.2 + score h l ≤ _ + ⟪w, P t.1 - P t.2 + discrepancy P l⟫
    rw [inner_add_right,inner_sub_right,List.length_cons,Nat.cast_succ]
    linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]

def Fits (P : X → E) (h : X → ℝ) (N : ℕ) (A : ℝ) :=
  ∀ l : List (X × X), l.length = N → ∃ w : E,
    ‖w‖^2 ≤ 2*153^2*(1+log (2*(N:ℝ))) ∧
    ∀ t ∈ l, |h t.1 - ⟪w,P t.1⟫| ≤ A ∧ |h t.2 - ⟪w,P t.2⟫| ≤ A

theorem estimate (hp : ∀ x, ‖P x‖ = 1) (hi : Integrable P μ) (hj : Integrable P ν)
    (he : (∫ x, P x ∂μ) = ∫ x, P x ∂ν) (hf : Integrable h μ) (hg : Integrable h ν)
    {N : ℕ} (hn : 0 < N) {A : ℝ} (fit : Fits P h N A) :
    ((∫ x, h x ∂μ) - (∫ y, h y ∂ν))/2 ≤ A+empirical N := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  have hp' : (0:ℝ) < N := by linarith
  have hlog := log_nonneg (show (1:ℝ) ≤ 2*N by linarith)
  let b := empirical N
  have hb : 0 ≤ b := by unfold b empirical; positivity
  have heq : b^2 * (2*N) = 2*153^2*(1+log (2*(N:ℝ))) := by
    unfold b empirical
    rw [mul_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  have ub (l : List (X × X)) (hl : l.length = N) :
      score h l ≤ (2*N*A+b*N) + (b/2)*‖discrepancy P l‖^2 := by
    obtain ⟨w,hw,hf'⟩ := fit l hl
    have hw' : ‖w‖ ≤ b*√(2*(N:ℝ)) := by
      rw [← heq,← sq_sqrt (show (0:ℝ) ≤ 2*N by positivity),← mul_pow] at hw
      exact le_of_sq_le_sq hw (by positivity)
    have hfit := sample_fit l w A hf'
    rw [hl] at hfit
    have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm w (discrepancy P l))
    have h₂ := mul_le_mul_of_nonneg_right hw' (norm_nonneg (discrepancy P l))
    have h₃ := sq_nonneg (√(2*(N:ℝ)) - ‖discrepancy P l‖)
    rw [sub_sq,sq_sqrt (by positivity)] at h₃
    linarith [mul_nonneg hb h₃]
  have hr := backwards hp hi hj he hf hg (div_nonneg hb (by norm_num)) N ub
  apply le_of_mul_le_mul_left _ hp'
  change _ ≤ _ * (A + b)
  linarith

theorem pairing (hp : ∀ x, ‖P x‖ = 1) (hi : Integrable P μ) (hj : Integrable P ν)
    (he : (∫ x, P x ∂μ) = ∫ x, P x ∂ν) (hf : Integrable h μ) (hg : Integrable h ν)
    {N d : ℕ} (hn : admissible d N) (fit : Fits P h N (2 + slack d N)) :
    |(∫ x, h x ∂μ) - (∫ y, h y ∂ν)|/2 ≤ 2 + slack d N + empirical N := by
  have h₁ := estimate hp hi hj he hf hg hn.1 fit
  have h₂ := estimate hp hj hi he.symm hg hf hn.1 fit
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
  constructor <;> linarith

end ProjectiveMomentLifting.Empirical
