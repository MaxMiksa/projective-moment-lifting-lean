import ProjectiveMomentLifting.MovingPacket

/-! Induction on a finite relation. At each step one further singular
test is inserted before passing to the scalar limit. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Filter Topology
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {Q : Submodule ℝ (F X)} {B M : ℝ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

theorem part_norm (p : Packet Q Y) (R : lawspace Q →ₗ[ℝ] Dual (F Y))
    (hm : ∀ i, ‖R (p.input i)‖ ≤ M) :
    ‖p.part R hm‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hm 0))
  intro f
  apply le_of_tendsto (p.rem_lim R hm f).norm
  exact Eventually.of_forall fun i => ((R (p.input i)).le_opNorm _).trans
    (mul_le_mul (hm i) (off_bound _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hm i)))

theorem cost_abs (p : Packet Q Y) (R : lawspace Q →ₗ[ℝ] Dual (F Y))
    (hm : ∀ i, ‖R (p.input i)‖ ≤ M) : |p.cost R| ≤ M := by
  apply le_of_tendsto (p.cost_lim R hm).abs
  apply Eventually.of_forall
  intro i
  rw [← Real.norm_eq_abs]
  exact ((R (p.input i)).le_opNorm _).trans ((mul_le_mul (hm i)
    (uniform_bound _ zero_le_one (fun y => (Real.norm_eq_abs _).trans_le (p.bound i y)))
    (norm_nonneg _) ((norm_nonneg _).trans (hm i))).trans_eq (mul_one _))

theorem insertion (p : Packet Q Y) (R : lawspace Q →ₗ[ℝ] Dual (F Y))
    (hm : ∀ i, ‖R (p.input i)‖ ≤ M) (σ : lawspace Q) (c a : ℝ)
    (ha : |a| ≤ 1) (ha' : c*a = |c|) (f : F Y) (hf : ‖f‖ ≤ 1) :
    Tendsto (fun i => R (σ + c • p.input i) (p.edit i a f)) along
      (𝓝 (R σ f + (|c| *p.cost R+c*p.part R hm f))) := by
  have h := (p.stable (R σ) a ha f hf).add
    (((p.cost_lim R hm).const_mul |c|).add ((p.rem_lim R hm f).const_mul c))
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [R.map_add,R.map_smul]
  change _ = R σ (p.edit i a f) + c * R (p.input i) (p.edit i a f)
  congr 1
  rw [Packet.edit,map_add,map_smul,smul_eq_mul,mul_add,← mul_assoc,ha']

theorem joint (P : I → Packet Q Y) (R : lawspace Q →ₗ[ℝ] Dual (F Y))
    (hb : 0 ≤ B) (hr : ∀ σ, ‖R σ‖ ≤ B*‖σ.val‖)
    (hm : ∀ j i, ‖R ((P j).input i)‖ ≤ M) (c : I → ℝ)
    (s : Finset I) (σ : lawspace Q) (f : F Y) (hf : ‖f‖ ≤ 1) :
    R σ f + ∑ j ∈ s, (|c j| *(P j).cost R+c j*(P j).part R (hm j) f) ≤
      B*(‖σ.val - ∑ j ∈ s, c j • (P j).L‖ + ∑ j ∈ s, |c j|) := by
  classical
  induction s using Finset.induction_on generalizing σ f with
  | empty =>
    simp only [Finset.sum_empty,sub_zero,add_zero]
    exact (eval_le _ _).trans ((mul_le_mul (hr σ) hf (norm_nonneg _)
      ((norm_nonneg _).trans (hr σ))).trans_eq (mul_one _))
  | @insert j s hj ih =>
    let p := P j
    let a : ℝ := if 0 ≤ c j then 1 else -1
    have ha : |a| ≤ 1 := by unfold a;split <;> norm_num
    have he : c j*a = |c j| := by
      unfold a
      split_ifs with h
      · rw [abs_of_nonneg h,mul_one]
      · rw [abs_of_neg (lt_of_not_ge h)];ring
    let A := ∑ l ∈ s, c l • (P l).L
    have h₁ := insertion p R (hm j) σ (c j) a ha he f hf
    have h₂ := tendsto_finset_sum s fun l _ =>
      (tendsto_const_nhds (x := |c l| *(P l).cost R)).add
        ((p.stable ((P l).part R (hm l)) a ha f hf).const_mul (c l))
    have h₃ := (((tendsto_const_nhds (x := σ.val)).sub
      ((p.near.const_smul (c j)).add (tendsto_const_nhds (x := A)))).norm.add_const
        (|c j|+∑ l ∈ s, |c l|)).const_mul B
    rw [Finset.sum_insert hj,Finset.sum_insert hj,Finset.sum_insert hj,← add_assoc]
    refine le_of_tendsto_of_tendsto (h₁.add h₂) h₃ (Eventually.of_forall fun i => ?_)
    apply (ih (σ+c j • p.input i) _ (p.editing a ha f hf i)).trans
    apply mul_le_mul_of_nonneg_left _ hb
    change ‖σ.val+c j • ((atom (p.z i)).val-p.Lm i)-A‖ + _ ≤
      ‖σ.val-(c j • p.Lm i + A)‖ + _
    rw [show σ.val+c j • ((atom (p.z i)).val-p.Lm i)-A =
      σ.val-(c j • p.Lm i + A)+c j • (atom (p.z i)).val by module,← add_assoc]
    apply add_le_add_right
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (atom_bound _))

end ProjectiveMomentLifting.Moving
