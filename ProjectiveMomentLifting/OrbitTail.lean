import ProjectiveMomentLifting.OrbitHead
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000
variable {P : ℕ → ℝ → ℝ} {B : Fin 12 → Columns} {f : Space → ℝ} {C : ℝ}
    {x z : Space} {k j : ℕ}

theorem off_integral (h : Expansion.Family P) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hk : 2 ≤ k) (hu : k ≤ 32) (hj : 33 ≤ j) :
    (∫ y, harmonic z k y * P j (height ℝ x y) ∂sphere ℝ x) = 0 := by
  obtain ⟨w,hw,ho⟩ := perpendicular hx
  have e := halfDisintegrate hx hx hw ho (axial_cont z (leg k))
    (axial_phase z (leg k)) (h.cont j)
  have hv : (∫ y, harmonic z k y * P j (height ℝ x y) ∂sphere ℝ x) =
      (∫ y, P j (height ℝ x y) * axial z (leg k) y ∂sphere ℝ x) / 4^k := by
    simp only [harmonic,zonal,axial,div_mul_eq_mul_div,← mul_div_assoc,integral_div,mul_comm]
  rw [hv,← e,← intervalIntegral.integral_div]
  have hh := h.orth j k
  rw [if_neg (by omega : j ≠ k)] at hh
  conv_rhs => rw [← mul_zero (zonal k (height ℝ z x)),← hh,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  dsimp only
  rw [profile_leg hx hw ho hz k hk hu _ ⟨sq_nonneg _,by nlinarith [hr.1,hr.2]⟩,h.low k hk hu]
  unfold zonal
  ring

def dcRow (h : Expansion.Family P) (B : Fin 12 → Columns) (x : Space) (j : ℕ) : Wave :=
  ⟨fun U _ => P j (height ℝ x (U.val (B 0 2))),continuous_pi fun _ =>
    (h.cont j).comp ((height_cont (𝕜 := ℝ) x).comp (eval_cont (𝕜 := ℝ) _))⟩

def dcSum (h : Expansion.Family P) (B : Fin 12 → Columns) (x : Space) (N : ℕ) : Wave :=
  ∑ j ∈ Finset.Icc 33 N, (Expansion.coeff P j / factorDC j) • dcRow h B x j

theorem dc_read {F : Rot → Samples} (hf : Good F) (h : Expansion.Family P) (hB : Planar B)
    {v : ℝ} (he : ∀ i, (∫ U : Rot, F U i * P k (height ℝ x (U.val (B i 2))) ∂uniform Rot) = v) :
    readout F hf (dcRow h B x k) = v := by
  apply read_const
  intro i
  have hi := he i
  rw [hB.third i] at hi
  change (∫ U : Rot, F U i *
    operator (fun _ => P k (height ℝ x (U.val (B 0 2)))) i ∂uniform Rot) = v
  simp only [constant_operator,hi]

theorem dc_gram (h : Expansion.Family P) (hB : Planar B) (hx : ‖x‖ = 1)
    (hg : ∀ j k, (∫ U : Rot, P j (height ℝ x (U.val (B 0 2))) *
      P k (height ℝ x (U.val (B 0 2))) ∂uniform Rot) = if j=k then 1/(4*(j:ℝ)+1) else 0)
    (N : ℕ) :
    gramForm (dcSum h B x N) (dcSum h B x N) ≤ 25/16 * residual := by
  have he (j k : ℕ) : gramForm (dcRow h B x j) (dcRow h B x k) =
      if j=k then 1/(4*(j:ℝ)+1) else 0 := by
    apply dc_read (good_cont _) h hB
    intro i
    rw [hB.third]
    exact hg j k
  apply le_trans _ (mul_le_mul_of_nonneg_left (Expansion.tail h N) (by norm_num : (0:ℝ) ≤ 25/16))
  simp only [dcSum,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,he]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi,if_pos rfl]
  · have hb := factor_bound (Finset.mem_Icc.mp hi).1
    have hp : 0 < factorDC i := by linarith
    have hh : 16 ≤ 25*(factorDC i)^2 := by nlinarith
    have h' : 1/(factorDC i)^2 ≤ 25/16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      exact hh
    apply le_trans _ (mul_le_mul_of_nonneg_right h'
      (show 0 ≤ (Expansion.coeff P i)^2/(4*(i:ℝ)+1) by positivity))
    exact le_of_eq (by ring)
  · intro j _ hj
    rw [if_neg hj]
    ring

end ProjectiveMomentLifting.Cyclic
