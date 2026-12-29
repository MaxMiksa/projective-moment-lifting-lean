import ProjectiveMomentLifting.FreeCoordinates

/-! Four explicit rays eliminate every quadratic form. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

open Quotient ComplexConjugate
variable {K : Type*} [RCLike K]

def ray (K : Type*) [RCLike K] (n : ℝ) : Vec K 4 :=
  plane 0 1 (n * Real.sqrt (1/(n^2+1))) (Real.sqrt (1/(n^2+1)))

lemma root_sq (n : ℝ) : Real.sqrt (1/(n^2+1)) ^ 2 = 1/(n^2+1) :=
  Real.sq_sqrt (by positivity)

lemma ray_unit (K : Type*) [RCLike K] (n : ℝ) : UnitVec (ray K n) := by
  apply plane_unit (by decide : (0 : Fin 4) ≠ 1)
  rw [mul_pow,root_sq]
  field_simp


lemma plane_data (K : Type*) [RCLike K] (x y : ℝ) :
    mass (plane (K := K) 0 1 x y) = y^2 ∧
    cross (plane (K := K) 0 1 x y) = -5*(x*y) := by
  simp [mass,cross,plane,RCLike.norm_ofReal,RCLike.mul_re]

lemma ray_data (K : Type*) [RCLike K] (n : ℝ) :
    mass (ray K n) = 1/(n^2+1) ∧ cross (ray K n) = -5*n*(1/(n^2+1)) := by
  unfold ray
  rw [(plane_data K _ _).1,(plane_data K _ _).2,root_sq]
  exact ⟨rfl,by linear_combination -5*n*root_sq n⟩

lemma ray_detector (K : Type*) [RCLike K] (n : ℝ) :
    detector (ray K n) = value (1/(n^2+1)) (-5*n*(1/(n^2+1))) := by
  rw [detector,(ray_data K n).1,(ray_data K n).2]

lemma ray_quad (A : Square K 4) (n : ℝ) :
    Q A (ray K n) = RCLike.re (A 0 0) * (n^2*(1/(n^2+1))) +
      RCLike.re (A 1 1)*(1/(n^2+1)) +
      (RCLike.re (A 0 1)+RCLike.re (A 1 0))*n*(1/(n^2+1)) := by
  rw [ray,plane_quad (by decide : (0 : Fin 4) ≠ 1),mul_pow,root_sq]
  linear_combination (RCLike.re (A 0 1)+RCLike.re (A 1 0))*n*root_sq n

/-- Integer weights for the signed evaluation functional. -/
theorem cancellation (A : Square K 4) :
    4000001 * (Q A (ray K (-2000)) - Q A (ray K 2000)) +
    10400 * (Q A (ray K 5) - Q A (ray K (-5))) = 0 := by
  simp only [ray_quad]
  ring

theorem distance_lower (A : Square K 4) {R : ℝ}
    (h : ∀ u, UnitVec u → |detector u - Q A u| ≤ R) :
    40104261/20052005 ≤ R := by
  have e (n : ℝ) := abs_le.mp (h _ (ray_unit K n))
  have a := (e (-2000)).2
  have b := (e 2000).1
  have c := (e 5).2
  have d := (e (-5)).1
  norm_num [ray_detector,value,Small,Large] at a b c d
  linarith only [a,b,c,d,cancellation A]
