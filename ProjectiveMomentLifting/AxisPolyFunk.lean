import ProjectiveMomentLifting.AxisPolySpan
import ProjectiveMomentLifting.AxisPolyEndpoint
import ProjectiveMomentLifting.AxisPolyPair

noncomputable section
namespace ProjectiveMomentLifting.AxisPoly
open Cyclic MeasureTheory Set
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open JointBound Haar
open scoped RealInnerProductSpace

/-! Orthogonality to the lower modes implies annihilation of all
lower powers. Latitude duality then forces the averaged polynomial
to be a multiple of the original one, with scale fixed at the pole. -/

theorem annihilates (k : ℕ) : Ann k (P k) := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | Continuous f ∧ Cyclic.ip (P k) f = 0}
      zero_mem' := ⟨continuous_const,by simp [Cyclic.ip]⟩
      add_mem' := by
        intro f g hf hg
        exact ⟨hf.1.add hg.1, (ip_add (continuous_P k) hf.1 hg.1).trans
          (by rw [hf.2,hg.2,add_zero])⟩
      smul_mem' := by
        intro c f hf
        exact ⟨continuous_const.mul hf.1, (ip_smul (P k) f c).trans (by rw [hf.2,mul_zero])⟩ }
  intro i hi
  have e : (fun t : ℝ => t^i) ∈ S := by
    apply power_of_initial
    intro j hj
    exact ⟨continuous_P j,(orthogonal k j).trans (if_neg (by omega))⟩
  exact e.2

theorem row_ann (k : ℕ) : Ann k (fun t => ev t (row (2*k))) := by
  intro i hi
  have h := annihilates k i hi
  simp only [Cyclic.ip,P,A,div_mul_eq_mul_div,intervalIntegral.integral_div] at h
  exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast (Nat.factorial_pos _).ne')

theorem row_size (k : ℕ) : (row (2*k)).length = k+1 := by rw [row_length]; omega

theorem row_one (k : ℕ) : ev 1 (row (2*k)) = ((2*k).factorial:ℝ) := by
  have e := at_one k
  unfold P A at e
  rw [div_eq_iff (by exact_mod_cast (Nat.factorial_pos _).ne'),one_mul] at e
  exact e

variable {x w z y : Space}

theorem row_profile (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫ = 0)
    (hz : ‖z‖ = 1) (k : ℕ) :
    ∀ t ∈ Icc (0:ℝ) 1, Haar.profile ℝ x w (axial z (row (2*k))) t =
      P k (height ℝ z x) * ev t (row (2*k)) := by
  have l := low_profile hx hw ho z (row (2*k))
  have g := low_ev (row (2*k))
  rw [row_size] at l g
  have a : Ann k (Haar.profile ℝ x w (axial z (row (2*k)))) := by
    intro i hi
    have h := low_profile hx hw ho z (monomial i)
    rw [mono_length] at h
    rw [ip_sym, ← show (fun t => ev t (monomial i)) = (fun t : ℝ => t^i)
      from funext (mono_eval i), profile_duality hx hw ho hz]
    exact (h.mono hi).2 _ (continuous_ev _) (row_ann k)
  have pos : (0:ℝ) < (2*k).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨c,hc⟩ := proportional l g a (row_ann k) (by rw [row_one]; exact pos.ne')
  have v := hc 1 ⟨zero_le_one,le_rfl⟩
  rw [row_one,Haar.profile,show meridian ℝ x w 1 = x by simp [meridian],
    average_fixed] at v
  have h : P k (height ℝ z x) = c := (div_eq_iff pos.ne').mpr v
  rw [h]
  exact hc

theorem latitude (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) (k : ℕ) :
    Haar.average ℝ x (fun u => P k (height ℝ z u)) y =
      P k (height ℝ z x) * P k (height ℝ x y) := by
  obtain ⟨w,hw,ho⟩ := perpendicular hx
  have h : Haar.average ℝ x (axial z (row (2*k))) y =
      P k (height ℝ z x) * ev (height ℝ x y) (row (2*k)) := by
    rw [← profile_eq hx hw ho (axial_phase _ _) hy]
    exact row_profile hx hw ho hz k _ (height_mem hx hy)
  simp only [Haar.average,axial,P,A,integral_div] at h ⊢
  rw [h,mul_div_assoc]

theorem funk (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1)
    (ho : ⟪x,y⟫ = 0) (k : ℕ) :
    Haar.average ℝ x (fun u => P k (height ℝ z u)) y =
      P k (height ℝ z x) * ((-1:ℝ)^k * central k / 4^k) := by
  have h : height ℝ x y = 0 := by simp [height,ho]
  rw [latitude hx hz hy,h,at_zero]

end ProjectiveMomentLifting.AxisPoly
