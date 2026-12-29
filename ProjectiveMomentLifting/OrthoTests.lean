import ProjectiveMomentLifting.OrthoCaps
import ProjectiveMomentLifting.OrthoMeasures
import ProjectiveMomentLifting.OrthoFit

/-! The full Borel cost of the orthant and its recoil. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoLaw
open MeasureTheory OrthoRows OrthoFit Quotient
open scoped ComplexConjugate BoundedContinuousFunction

variable {K : Type*} [RCLike K] {d : ℕ} {a U V R : ℝ}
local notation "Y" => Frames K d
local notation "X" => Square K d
local notation "D" => (Square K d →ᵇ ℝ)

def total (f : Vec K d → ℝ) (M : X) := ∑ i, f (M i)
def tr (A : X) := ∑ i, RCLike.re (A i i)

theorem total_err {f : Vec K d → ℝ} {A M : X}
    (hf : ∀ x, UnitVec x → |f x-Q A x| ≤ R) (hm : ∀ i, UnitVec (M i)) :
    |total f M-total (Q A) M| ≤ d*R := by
  unfold total
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf (M i) (hm i))

theorem rotation (hd : 3 ≤ d) (a : ℝ) (A : X) :
    total (Q A) (w K d a) + total (Q A) (v K d a) = tr A + total (Q A) (t K d) := by
  unfold tr total
  rw [← sum_Q_basis A (basis_e K d),← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Q_rotation hd a A i

theorem ray (F : D) : Finite.BorelRay (F ∘ P) := by
  refine ⟨by rw [← BorelSpace.measurable_eq]; exact (F.continuous.comp continuous_P).measurable,⟨‖F‖,
    fun x _ => (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)⟩,?_⟩
  intro x _ z hz
  apply congrArg (⇑F)
  funext i j
  simp only [P,map_mul]
  rw [show z*x i*(conj z*conj (x j)) = z*conj z*(x i*conj (x j)) by ring]
  simp [RCLike.mul_conj,hz]

variable [MeasurableSpace K] [BorelSpace K] (β : Measure (Frames K d)) [IsProbabilityMeasure β]

theorem mean_abs {f : Y → ℝ} (hf : Integrable f β) (h : ∀ᵐ y ∂β, |f y| ≤ R) :
    |∫ y, f y ∂β| ≤ R := by
  refine (abs_integral_le_integral_abs).trans ?_
  simpa using integral_mono_ae hf.abs (integrable_const R) h

theorem tail_err (j : Fin d) (hflat : ∀ᵐ y ∂β, y.val j = s K d) (hd : 3 ≤ d)
    {f : Vec K d → ℝ} {A : X}
    (hi : Integrable (fun y : Y => total f y.val) β)
    (hf : ∀ x, UnitVec x → |f x-Q A x| ≤ R) :
    |(∫ y, total f y.val ∂β)-tr A-(f (s K d)-Q A (s K d))| ≤ ((d:ℝ)-1)*R := by
  have h : ∀ᵐ y ∂β, |total f y.val-tr A-(f (s K d)-Q A (s K d))| ≤ ((d:ℝ)-1)*R := by
    filter_upwards [hflat] with y hy
    rw [← hy,tr,← sum_Q_basis A y.property,total,← Finset.sum_sub_distrib,
      ← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h' := Finset.sum_le_sum (s := Finset.univ.erase j)
      (fun i _ => hf _ (row_unit y.property i))
    simpa [Finset.card_erase_of_mem (Finset.mem_univ j),Nat.cast_sub (by omega : 1 ≤ d)] using h'
  have hi' : Integrable (fun y : Y => total f y.val - tr A) β := hi.sub (integrable_const _)
  have h' := mean_abs β (f := fun y : Y => total f y.val - tr A - (f (s K d) - Q A (s K d)))
    (hi'.sub (integrable_const _)) h
  rw [integral_sub hi' (integrable_const _),integral_sub hi (integrable_const _)] at h'
  simpa using h'

set_option maxHeartbeats 1500000 in
theorem tested (j : Fin d) (hflat : ∀ᵐ y ∂β, y.val j = s K d)
    (hd : 3 ≤ d) (ha : 0 ≤ a) (ha1 : a ≤ 1) (fit : Fits K d U V)
    (F : D) (hr : 0 ≤ R) (hb : ∀ M, Quotient.Basis M → |total (F ∘ P) M| ≤ R) :
    |Prices.functional (main β j a) (neg K d) F| ≤ min ((2*U+2)*q d a) (V+2/d)*R ∧
    |Prices.functional (rem β j a) (opp K d a) F| ≤ min ((4*U+2)*q d a) (2*U)*R := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have dp : 0 < (d:ℝ) := by linarith
  let f := (⇑F) ∘ P
  have hi : Integrable (fun y : Y => total f y.val) β :=
    integrable_finset_sum _ (fun i _ => Prices.integrable
      (F.continuous.measurable.comp (colMeasurable i))
      (fun y => (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)) β)
  have hB := mean_abs β hi (Filter.Eventually.of_forall fun y => hb _ y.property)
  have hE := hb _ (basis_e K d)
  obtain ⟨⟨A,_,hA⟩,L,hL,hC⟩ := fit.2.2.2 f (ray F) R hr hb
  have he := total_err hA (row_unit (basis_e K d))
  unfold total at he
  rw [sum_Q_basis A (basis_e K d)] at he
  have h₁ := small hd' ha ha1 (q := q d a) rfl fit.1 hr hB hE
    (total_err hA (unit_w K hd a)) (hA _ (unit_s K hd)) he
    (total_err hA (unit_t K hd)) (total_err hA (unit_v K hd a))
    (sum_Q_w hd a A) (rotation hd a A)
  have h₂ := large hd' ha ha1 (q := q d a) rfl (tail_err β j hflat hd hi hA) he
    (total_err hA (unit_t K hd)) (total_err hA (unit_v K hd a))
    (sum_Q_w hd a A) (rotation hd a A)
  have h₃ := trace_cap hd' ha ha1 (q := q d a) rfl (tail_err β j hflat hd hi hC) hL hE
    (total_err hC (unit_w K hd a)) (sum_Q_w hd a L)
  have hm := F.continuous.measurable
  have hc (z) : |F z| ≤ ‖F‖ := (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm z)
  have eq (u z x : ℝ) : |u| ≤ min z x*R ↔ |(d:ℝ)*u| ≤ d*(z*R) ∧ |(d:ℝ)*u| ≤ d*(x*R) := by
    rw [abs_mul,abs_of_pos dp,mul_le_mul_iff_of_pos_left dp,mul_le_mul_iff_of_pos_left dp]
    rcases le_total z x with h|h
    · rw [min_eq_left h]
      exact ⟨fun l => ⟨l,l.trans (mul_le_mul_of_nonneg_right h hr)⟩,And.left⟩
    · rw [min_eq_right h]
      exact ⟨fun l => ⟨l.trans (mul_le_mul_of_nonneg_right h hr),l⟩,And.right⟩
  change |(∫ z, F z ∂main β j a) - ∫ z, F z ∂neg K d| ≤ _ ∧
    |(∫ z, F z ∂rem β j a) - ∫ z, F z ∂opp K d a| ≤ _
  rw [integral_main β j hflat hd ha ha1 hm hc,integral_neg hm hc,
    integral_rem β j hflat hd ha ha1 hm hc,integral_opp hd ha ha1 hm hc,eq,eq]
  have eq₁ (w b e : ℝ) :
      (d:ℝ)*(q d a/d*w+(1-a^2)/d*b-1/d*e) = q d a*w+(1-a^2)*b-e := by field_simp <;> ring
  have eq₂ (t b v e : ℝ) :
      (d:ℝ)*(q d a/d*t+(1-a^2)/d*b-(q d a/d*v+(1-q d a)*(1/d*e))) =
      q d a*(t-v)+(1-a^2)*b-(1-q d a)*e := by field_simp <;> ring
  simp only [eq₁,eq₂]
  exact ⟨⟨h₁.1,h₃⟩,h₁.2,h₂⟩

end ProjectiveMomentLifting.OrthoLaw
