import ProjectiveMomentLifting.GramProjection
import ProjectiveMomentLifting.GramProfile
import ProjectiveMomentLifting.JointBound

noncomputable section
open Real Set ProjectiveMomentLifting.RealIntegral
namespace ProjectiveMomentLifting.JointBound.Angular

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000


def contribution (x : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range 13, (projectedCoeff x i * projectedCoeff x j) *
    (2 / ((2*((i+j:ℕ):ℝ)+1)*(2*((i+j:ℕ):ℝ)+3)))

theorem term0 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g0 = 3925365658460677765077579368025292800000000000000 * contribution x 0 := by
  rw [← prod0, even_mul, ← row0]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g1 = 3925365658460677765077579368025292800000000000000 * contribution x 1 := by
  rw [← prod1, even_mul, ← row1]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term2 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g2 = 3925365658460677765077579368025292800000000000000 * contribution x 2 := by
  rw [← prod2, even_mul, ← row2]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term3 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g3 = 3925365658460677765077579368025292800000000000000 * contribution x 3 := by
  rw [← prod3, even_mul, ← row3]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term4 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g4 = 3925365658460677765077579368025292800000000000000 * contribution x 4 := by
  rw [← prod4, even_mul, ← row4]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term5 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g5 = 3925365658460677765077579368025292800000000000000 * contribution x 5 := by
  rw [← prod5, even_mul, ← row5]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term6 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g6 = 3925365658460677765077579368025292800000000000000 * contribution x 6 := by
  rw [← prod6, even_mul, ← row6]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term7 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g7 = 3925365658460677765077579368025292800000000000000 * contribution x 7 := by
  rw [← prod7, even_mul, ← row7]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term8 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g8 = 3925365658460677765077579368025292800000000000000 * contribution x 8 := by
  rw [← prod8, even_mul, ← row8]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term9 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g9 = 3925365658460677765077579368025292800000000000000 * contribution x 9 := by
  rw [← prod9, even_mul, ← row9]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term10 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g10 = 3925365658460677765077579368025292800000000000000 * contribution x 10 := by
  rw [← prod10, even_mul, ← row10]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term11 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g11 = 3925365658460677765077579368025292800000000000000 * contribution x 11 := by
  rw [← prod11, even_mul, ← row11]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring

theorem term12 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x g12 = 3925365658460677765077579368025292800000000000000 * contribution x 12 := by
  rw [← prod12, even_mul, ← row12]
  simp only [odd_cons, odd_nil, component0 hx, component1 hx, component2 hx, component3 hx, component4 hx, component5 hx, component6 hx, component7 hx, component8 hx, component9 hx, component10 hx, component11 hx, component12 hx]
  unfold contribution
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty]
  norm_num
  ring


theorem eval_gram {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    evenEval x result = 3925365658460677765077579368025292800000000000000 * gram x := by
  rw [← total]
  simp only [even_add, term0 hx, term1 hx, term2 hx, term3 hx, term4 hx, term5 hx, term6 hx, term7 hx, term8 hx, term9 hx, term10 hx, term11 hx, term12 hx]
  change _ = _ * ∑ i ∈ Finset.range 13, contribution x i
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty, mul_add, mul_zero, zero_add]

end ProjectiveMomentLifting.JointBound.Angular

namespace ProjectiveMomentLifting.JointBound
open Angular

theorem gram_eq_profile (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) (π/6)) :
    gram θ = profile θ := by
  exact mul_left_cancel₀ (by norm_num : (3925365658460677765077579368025292800000000000000 : ℝ) ≠ 0)
    ((eval_gram ht).symm.trans (eval_result θ))

theorem radialIdentity : RadialIdentity :=
  fun θ ht => (radialGram θ).trans (gram_eq_profile θ ht)

end ProjectiveMomentLifting.JointBound
