import ProjectiveMomentLifting.OrbitForm
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000

variable {ι : Type*} [Fintype ι]

def diff (a b : Law ι) (i : ι) : ℝ := (a.w i-b.w i)/2

theorem diff_bound (a b : Law ι) : ∑ i, |diff a b i| ≤ 1 := by
  calc
    _ ≤ ∑ i, (a.w i+b.w i)/2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [diff,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (by simpa only [abs_of_nonneg (a.pos i), abs_of_nonneg (b.pos i)] using abs_sub (a.w i) (b.w i)) (by norm_num)
    _ = 1 := by rw [← Finset.sum_div,Finset.sum_add_distrib,a.mass,b.mass];norm_num

def mixWave (a b : Law ι) (v : ι → Wave) := ∑ i, diff a b i • v i

theorem combined (a b : Law ι) (v w : ι → Wave) :
    gramForm (mixWave a b v) (mixWave a b w) =
    ∑ i, ∑ j, diff a b i * diff a b j * gramForm (v i) (w j) := by
  simp only [mixWave,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem combined_self (a b : Law ι) (v : ι → Wave) :
    gramForm (mixWave a b v) (mixWave a b v) =
    let g := fun i j => gramForm (v i) (v j)
    (pairAvg a a g + pairAvg b b g - 2 * pairAvg a b g)/4 := by
  let g := fun i j => gramForm (v i) (v j)
  have e : pairAvg b a g = pairAvg a b g := by
    rw [← avg_swap a b g]
    exact congrArg _ (funext fun i => funext fun j => gram_symm (v j) (v i))
  rw [combined]
  calc
    _ = (pairAvg a a g + pairAvg b b g - pairAvg a b g - pairAvg b a g)/4 := by
      simp only [pairAvg,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold diff g
      ring
    _ = _ := by rw [e];dsimp only [g];ring

theorem gram_abs {x y : Wave} {C : ℝ} (hx : gramForm x x ≤ C) (hy : gramForm y y ≤ C) :
    |gramForm x y| ≤ C := by
  have ep := gram_pos (x+y)
  have em := gram_pos (x-y)
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,gram_symm y x] at ep em
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem combined_bound (a b : Law ι) (v : ι → Wave) {C : ℝ} (hc : 0 ≤ C)
    (hv : ∀ i, gramForm (v i) (v i) ≤ C) :
    gramForm (mixWave a b v) (mixWave a b v) ≤ C := by
  rw [combined]
  calc
    _ ≤ ∑ i, ∑ j, |diff a b i| * |diff a b j| * C := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (gram_abs (hv i) (hv j)) (by positivity)
    _ ≤ C := by
      rw [show (∑ i, ∑ j, |diff a b i| * |diff a b j| * C) =
        (∑ i, |diff a b i|) * (∑ j, |diff a b j|) * C by
          simp only [Finset.sum_mul,Finset.mul_sum]
          rw [Finset.sum_comm]]
      exact mul_le_of_le_one_left hc (mul_le_one₀ (diff_bound _ _) (by positivity) (diff_bound _ _))

open Quotient in
theorem uniform_ceiling (a b : Law ι) (v : ι → Vec ℝ 3)
    (hv : ∀ i, UnitVec (v i)) (h : EqualMoment a b v) :
    (pairAvg a a (kernel v) + pairAvg b b (kernel v) - 2*pairAvg a b (kernel v))/4 +
      25/16 * residual ≤ 38885/1000000 := by
  have he := mean_eq h
  have e := finite_ceiling a b (projector ∘ v) (fun i => unit_projector (hv i)) he
    (fun i j => by rw [Function.comp_apply, Function.comp_apply, gram]; positivity)
  rw [kernel_avg, kernel_avg, kernel_avg, he]
  unfold energy at e
  dsimp only at e ⊢
  linarith [residual_lt]

end ProjectiveMomentLifting.Cyclic
