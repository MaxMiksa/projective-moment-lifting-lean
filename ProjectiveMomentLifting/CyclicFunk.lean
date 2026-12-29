import ProjectiveMomentLifting.CyclicLatitude
import ProjectiveMomentLifting.CyclicOrthogonal

noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 1800000
variable {x w z : Space}

def monomial : ℕ → List ℤ
  | 0 => [1]
  | n+1 => 0 :: monomial n

theorem mono_eval (n : ℕ) (t : ℝ) : ev t (monomial n) = t^n := by
  induction n with
  | zero => simp [monomial,ev]
  | succ n ih => simp [monomial,ev,ih,pow_succ']

theorem mono_length (n : ℕ) : (monomial n).length = n+1 := by
  induction n <;> simp [monomial, *]

theorem profile_duality (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫ = 0)
    (hz : ‖z‖ = 1) (p q : List ℤ) :
    ip (fun t => ev t q) (Haar.profile ℝ x w (axial z p)) =
      ip (fun t => ev t p) (Haar.profile ℝ x w (axial z q)) := by
  have e (r s : List ℤ) : ip (fun t => ev t s) (Haar.profile ℝ x w (axial z r)) =
      ∫ y, axial x s y * axial z r y ∂sphere ℝ x :=
    halfDisintegrate hx hx hw ho (axial_cont z r) (axial_phase z r) (continuous_ev s)
  rw [e, e]
  let U := rotation ℝ (hx.trans hz.symm)
  have ux : U.val x = z := rotation_self _
  have uz : U.val z = x := by
    have h : U.val (x+z) = x+z := by
      have eq : ⟪x-z,x+z⟫ = 0 := by
        rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_comm x z,
          real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,hz]
        ring
      unfold U
      rw [rotation_apply,eq,zero_div,zero_smul,sub_zero]
    rw [map_add, ux, add_comm x z] at h
    exact add_left_cancel h
  rw [← sphereTurn x U ((axial_cont x q).mul (axial_cont z p))]
  apply integral_congr_ae
  filter_upwards with y
  have eq (a : Space) : height ℝ (U.val a) (U.val y) = height ℝ a y := by
    unfold height
    rw [unitary.inner_map_map]
  have ex := eq x
  have ez := eq z
  rw [ux] at ex
  rw [uz] at ez
  simp only [axial,ex,ez,mul_comm]

theorem leg_length (k : ℕ) : (leg k).length = k+1 := by simp [leg]

theorem leg_one (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 32) :
    ev 1 (leg k) = (4:ℝ)^k := by
  rw [ev_one, (mode_correct hk hu).2.2.1]
  simp

theorem profile_leg (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫ = 0)
    (hz : ‖z‖ = 1) (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 32) :
    ∀ t ∈ Icc (0:ℝ) 1, Haar.profile ℝ x w (axial z (leg k)) t =
      zonal k (height ℝ z x) * ev t (leg k) := by
  have l := low_profile hx hw ho z (leg k)
  have g := low_ev (leg k)
  rw [leg_length] at l g
  have a : Ann k (Haar.profile ℝ x w (axial z (leg k))) := by
    intro i hi
    have h := low_profile hx hw ho z (monomial i)
    rw [mono_length] at h
    rw [ip_sym, ← show (fun t => ev t (monomial i)) = (fun t : ℝ => t^i)
      from funext (mono_eval i), profile_duality hx hw ho hz]
    exact (h.mono hi).2 _ (continuous_ev _) (leg_ann _ hu)
  obtain ⟨c,hc⟩ := proportional l g a (leg_ann _ hu)
    (by rw [leg_one k hk hu]; positivity)
  have v := hc 1 ⟨zero_le_one,le_rfl⟩
  rw [leg_one k hk hu, Haar.profile, show meridian ℝ x w 1 = x by simp [meridian],
    average_fixed] at v
  have h : zonal k (height ℝ z x) = c := (div_eq_iff (by positivity)).mpr v
  rw [h]
  exact hc

theorem perpendicular (hx : ‖x‖ = 1) :
    ∃ w : Space, ‖w‖ = 1 ∧ ⟪x,w⟫ = 0 := by
  obtain ⟨b,hb⟩ := Positive.basis_through (𝕜 := ℝ) (by simp [Space]) (0 : Fin 3) hx
  refine ⟨b 1, b.norm_eq_one _, ?_⟩
  rw [← hb]
  exact b.orthonormal.2 (by decide)

theorem average_leg (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) {y : Space} (hy : ‖y‖ = 1)
    (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 32) :
    Haar.average ℝ x (axial z (leg k)) y =
      zonal k (height ℝ z x) * axial x (leg k) y := by
  obtain ⟨w,hw,ho⟩ := perpendicular hx
  rw [← profile_eq hx hw ho (axial_phase _ _) hy]
  exact profile_leg hx hw ho hz k hk hu _ (height_mem hx hy)

end ProjectiveMomentLifting.Cyclic
