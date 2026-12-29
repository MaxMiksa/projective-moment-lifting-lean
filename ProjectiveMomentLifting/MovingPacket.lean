import ProjectiveMomentLifting.MovingLimit

/-! Simultaneous extraction of the part missing the singular set. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Filter Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {Q : Submodule ℝ (F X)}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

open Classical in
structure Packet (Q : Submodule ℝ (F X)) (Y : Type*) [MeasurableSpace Y] where
  z : ℕ → X
  L : Dual (F X)
  Lm : ℕ → Dual (F X)
  near : Tendsto Lm along (𝓝 L)
  valid : ∀ i, (atom (z i)).val - Lm i ∈ lawspace Q
  s : ℕ → Set Y
  hs : ∀ i, MeasurableSet (s i)
  cap : ℕ
  sparse : ∀ (a : Finset ℕ) (y : Y), (a.filter (fun i => y ∈ s i)).card ≤ cap
  spike : ℕ → F Y
  bound : ∀ i y, |value (spike i) y| ≤ 1
  support : ∀ i y, y ∉ s i → value (spike i) y = 0

namespace Packet
variable (p : Packet Q Y)
def input (i : ℕ) : lawspace Q := ⟨_,p.valid i⟩
def edit (i : ℕ) (a : ℝ) (f : F Y) := a • p.spike i + off (p.s i) (p.hs i) f

theorem editing (a : ℝ) (ha : |a| ≤ 1) (f : F Y) (hf : ‖f‖ ≤ 1) (i : ℕ) :
    ‖p.edit i a f‖ ≤ 1 := by
  apply uniform_bound _ zero_le_one
  intro y
  change ‖a * value (p.spike i) y + value (off _ _ f) y‖ ≤ _
  rw [off_apply]
  by_cases h : y ∈ p.s i
  · simp only [Set.indicator_of_not_mem (show y ∉ (p.s i)ᶜ from fun e => e h),
      add_zero,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul ha (p.bound i y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [Set.indicator_of_mem (Set.mem_compl h),p.support i y h,mul_zero,zero_add]
    exact (value_bound f y).trans hf

private theorem dual_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Dual V) (x y : V) : L (x-y) = L x - L y := map_sub L x y

theorem stable (J : Dual (F Y)) (a : ℝ) (ha : |a| ≤ 1) (f : F Y) (hf : ‖f‖ ≤ 1) :
    Tendsto (fun i => J (p.edit i a f)) along (𝓝 (J f)) := by
  classical
  have hu : ∀ (b : Finset ℕ) (y : Y),
      ∑ i ∈ b, |value (p.edit i a f - f) y| ≤ p.cap*2 := by
    intro b y
    calc
      _ ≤ ∑ i ∈ b, if y ∈ p.s i then (2:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        change |value (p.edit i a f) y - value f y| ≤ _
        split_ifs with h
        · have h₁ := (value_bound (p.edit i a f) y).trans (p.editing a ha f hf i)
          have h₂ := (value_bound f y).trans hf
          simp only [Real.norm_eq_abs] at h₁ h₂
          exact (abs_sub _ _).trans (by linarith)
        · change |a*value (p.spike i) y + value (off _ _ f) y - value f y| ≤ _
          simp [off_apply,p.support i y h,h]
      _ ≤ _ := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact p.sparse b y
  have h := disappears J _ (by positivity : (0:ℝ) ≤ p.cap*2) hu
  have e (i) : J (p.edit i a f - f) = J (p.edit i a f) - J f :=
    dual_sub J _ _
  simpa only [e,sub_add_cancel,zero_add] using h.add_const (J f)

variable (R : lawspace Q →ₗ[ℝ] Dual (F Y)) {M : ℝ}

def cost := limUnder along (fun i => R (p.input i) (p.spike i))
def remainder (f : F Y) :=
  limUnder along (fun i => R (p.input i) (off (p.s i) (p.hs i) f))

theorem cost_lim (hm : ∀ i, ‖R (p.input i)‖ ≤ M) :
    Tendsto (fun i => R (p.input i) (p.spike i)) along (𝓝 (p.cost R)) := by
  apply converge (M := M*1)
  intro i
  rw [← Real.norm_eq_abs]
  exact ((R (p.input i)).le_opNorm _).trans (mul_le_mul (hm i)
    (uniform_bound _ zero_le_one (fun y => (Real.norm_eq_abs _).trans_le (p.bound i y)))
    (norm_nonneg _) ((norm_nonneg _).trans (hm i)))

theorem rem_lim (hm : ∀ i, ‖R (p.input i)‖ ≤ M) (f : F Y) :
    Tendsto (fun i => R (p.input i) (off (p.s i) (p.hs i) f)) along (𝓝 (p.remainder R f)) := by
  apply converge (M := M*‖f‖)
  intro i
  rw [← Real.norm_eq_abs]
  exact ((R (p.input i)).le_opNorm _).trans (mul_le_mul (hm i) (off_bound _ _ _)
    (norm_nonneg _) ((norm_nonneg _).trans (hm i)))

def part (hm : ∀ i, ‖R (p.input i)‖ ≤ M) : Dual (F Y) :=
  LinearMap.mkContinuous
    { toFun := p.remainder R
      map_add' := fun f g => by
        apply tendsto_nhds_unique (p.rem_lim R hm _)
        simp only [map_add]
        exact (p.rem_lim R hm _).add (p.rem_lim R hm _)
      map_smul' := fun a f => by
        apply tendsto_nhds_unique (p.rem_lim R hm _)
        simp only [map_smul,RingHom.id_apply,smul_eq_mul]
        exact (p.rem_lim R hm _).const_mul a }
    M (fun f => by
      apply le_of_tendsto (p.rem_lim R hm f).norm
      exact Eventually.of_forall fun i => ((R (p.input i)).le_opNorm _).trans
        (mul_le_mul (hm i) (off_bound _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hm i))))

end Packet
end ProjectiveMomentLifting.Moving
