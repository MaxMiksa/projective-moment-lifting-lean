import ProjectiveMomentLifting.FreeRays

/-! Two explicit orthonormal frames attain the opposite endpoints. -/

noncomputable section
open Finset
namespace ProjectiveMomentLifting.Free

set_option maxHeartbeats 1000000

open Quotient ComplexConjugate
variable {K : Type*} [RCLike K]

def block (K : Type*) [RCLike K] (x y : ℝ) : Square K 4 :=
  ![![(x : K),y,0,0], ![(y : K),-x,0,0], ![0,0,1,0], ![0,0,0,1]]

lemma block_basis (K : Type*) [RCLike K] {x y : ℝ} (h : x^2+y^2 = 1) :
    Quotient.Basis (block K x y) := by
  have e : (x : K)*(x : K)+(y : K)*(y : K) = 1 := by
    rw [← sq,← sq,← RCLike.ofReal_pow,← RCLike.ofReal_pow,← RCLike.ofReal_add,h]
    simp
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [block,Fin.sum_univ_succ,e] <;> first | ring1 | linear_combination e

theorem complete_ray (K : Type*) [RCLike K] (n : ℝ) :
    ∃ U : Square K 4, Quotient.Basis U ∧ U 0 = ray K n := by
  let y := Real.sqrt (1/(n^2+1))
  refine ⟨block K (n*y) y,block_basis K ?_,?_⟩
  · unfold y
    rw [mul_pow,root_sq]
    field_simp

  · funext i
    fin_cases i <;> simp [block,ray,plane,y]

theorem negative_frame (K : Type*) [RCLike K] :
    ∃ U : Square K 4, Quotient.Basis U ∧ ∑ i, detector (U i) = -1 := by
  obtain ⟨U,hu,e⟩ := complete_ray K 2000
  refine ⟨U,hu,small_sum (table_of_basis hu) 0 ?_⟩
  change Small (mass (U 0)) (cross (U 0))
  rw [e,(ray_data K _).1,(ray_data K _).2]
  norm_num [Small]

theorem positive_frame (K : Type*) [RCLike K] :
    ∃ U : Square K 4, Quotient.Basis U ∧ ∑ i, detector (U i) = 1 := by
  obtain ⟨U,hu,e⟩ := complete_ray K (-2000)
  refine ⟨U,hu,?_⟩
  have h : Small (mass (U 0)) (-cross (U 0)) := by
    rw [e,(ray_data K _).1,(ray_data K _).2]
    norm_num [Small]
  have b := small_sum (table_of_basis hu).flip 0 h
  simp only [value_neg,sum_neg_distrib] at b
  unfold detector
  linarith

theorem radius (K : Type*) [RCLike K] :
    IsLeast (Radii (detector (K := K))) 1 := by
  refine ⟨⟨0,fun U hu => by simpa using frame_bound hu⟩,?_⟩
  rintro R ⟨m,h⟩
  obtain ⟨U,u,eu⟩ := negative_frame K
  obtain ⟨V,v,ev⟩ := positive_frame K
  have a := (abs_le.mp (h U u)).1
  have b := (abs_le.mp (h V v)).2
  linarith
