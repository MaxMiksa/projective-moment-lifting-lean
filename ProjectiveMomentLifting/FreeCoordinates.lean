import ProjectiveMomentLifting.FreePure
import ProjectiveMomentLifting.Finite

/-! Real coordinate statistics of an orthonormal frame over either field. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

open Quotient ComplexConjugate
variable {K : Type*} [RCLike K]

def mass (u : Vec K 4) := ‖u 1‖^2
def cross (u : Vec K 4) := -5 * RCLike.re (u 0 * conj (u 1))
def detector (u : Vec K 4) := value (mass u) (cross u)

lemma cross_sq (u : Vec K 4) : cross u ^ 2 ≤ 25 * ‖u 0‖^2 * mass u := by
  let w := u 0 * conj (u 1)
  have e : ‖u 0‖^2 * ‖u 1‖^2 = RCLike.re w ^ 2 + RCLike.im w ^ 2 := by
    rw [sq (RCLike.re w),sq (RCLike.im w),← RCLike.norm_sq_eq_def]
    simp [w,norm_mul,mul_pow]
  unfold cross mass
  change (-5*RCLike.re w)^2 ≤ _
  nlinarith only [e,sq_nonneg (RCLike.im w)]

lemma table_of_basis {U : Square K 4} (hu : Quotient.Basis U) :
    Table (fun i => ‖U i 0‖^2) (fun i => mass (U i)) (fun i => cross (U i)) := by
  have b : Quotient.Basis (fun i j => U j i) := ⟨hu.2,hu.1⟩
  refine ⟨fun _ => sq_nonneg _,fun _ => sq_nonneg _,fun i => cross_sq _,
    row_unit b 0,row_unit b 1,?_⟩
  have e := congrArg RCLike.re (hu.1 0 1)
  simp only [map_sum,if_neg (show (0 : Fin 4) ≠ 1 by decide),map_zero] at e
  simp only [cross,← mul_sum,e,mul_zero]

theorem frame_bound {U : Square K 4} (hu : Quotient.Basis U) :
    |∑ i, detector (U i)| ≤ 1 := compensation (table_of_basis hu)

lemma phase (u : Vec K 4) (w : K) (hw : ‖w‖ = 1) :
    detector (fun i => w*u i) = detector u := by
  have e : w*u 0*conj (w*u 1) = u 0*conj (u 1) := by
    rw [map_mul,show w*u 0*(conj w*conj (u 1)) = (w*conj w)*(u 0*conj (u 1)) by ring,
      RCLike.mul_conj,hw]
    simp
  simp only [detector,mass,cross,norm_mul,hw,one_mul,e]

lemma value_bound {t z : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hz : z^2 ≤ 25) :
    |value t z| ≤ 10 := by
  have p (y : ℝ) : 0 ≤ payment t y ∧ payment t y ≤ 2 := by
    have b : bonus t ≤ 13/5*t := min_le_right _ _
    unfold payment
    split_ifs <;> constructor <;> linarith [bonus_nonneg ht]
  have b (y : ℝ) (hy : y^2 ≤ 25) : 0 ≤ H (max y 0) ∧ H (max y 0) ≤ 10 := by
    simp only [H,max_def]
    split_ifs <;> constructor <;> nlinarith
  have f : -10 ≤ F z ∧ F z ≤ 10 := by
    unfold F
    constructor <;> linarith [b z hz,b (-z) (by simpa)]
  unfold value ordinary
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [p z,p (-z)]

lemma detector_bound (u : Vec K 4) (h : UnitVec u) : |detector u| ≤ 10 := by
  have e (i : Fin 4) : ‖u i‖^2 ≤ 1 :=
    (single_le_sum (f := fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq h
  apply value_bound (sq_nonneg _) (e 1)
  have c := cross_sq u
  unfold mass at c
  nlinarith [e 0,e 1,sq_nonneg ‖u 0‖]
