import ProjectiveMomentLifting.MovingPacket

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Filter Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {Q : Submodule ℝ (F X)}
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000

private theorem perturbed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ → Dual V) {M : ℝ} (hm : ∀ i, ‖J i‖ ≤ M)
    (f : ℕ → V) (v : V) (hf : Tendsto f along (𝓝 v))
    {c : ℝ} (hc : Tendsto (fun i => J i v) along (𝓝 c)) :
    Tendsto (fun i => J i (f i)) along (𝓝 c) := by
  have hu : Tendsto (fun i => J i (f i-v)) along (𝓝 0) := by
    apply squeeze_zero_norm (a := fun i => M*‖f i-v‖)
    · exact fun i => ((J i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _))
    · simpa only [sub_self,norm_zero,mul_zero] using ((hf.sub_const v).norm.const_mul M)
  simpa only [map_sub,sub_add_cancel,zero_add] using hu.add hc

theorem Packet.vary (p : Packet Q Y) (R : lawspace Q →ₗ[ℝ] Dual (F Y)) {M : ℝ}
    (hm : ∀ i, ‖R (p.input i)‖ ≤ M) (f : ℕ → F Y) (v : F Y) (hf : Tendsto f along (𝓝 v))
    (T : ℝ) : Tendsto (fun i => R (p.input i)
      (T • p.spike i + off (p.s i) (p.hs i) (f i))) along
        (𝓝 (T*p.cost R+p.part R hm v)) := by
  let J (i : ℕ) : Dual (F Y) :=
    (R (p.input i)).comp ((off (p.s i) (p.hs i)).mkContinuous 1
      (fun g => by rw [one_mul];exact off_bound _ _ _))
  have hj (i) : ‖J i‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hm i))
    intro g
    exact ((R (p.input i)).le_opNorm _).trans
      (mul_le_mul (hm i) (off_bound _ (p.hs i) g) (norm_nonneg _) ((norm_nonneg _).trans (hm i)))
  have h := ((p.cost_lim R hm).const_mul T).add (perturbed J hj f v hf (p.rem_lim R hm v))
  simp only [map_add,map_smul,smul_eq_mul]
  exact h

end ProjectiveMomentLifting.Moving
