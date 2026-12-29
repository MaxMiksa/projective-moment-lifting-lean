import ProjectiveMomentLifting.CyclicCeiling
import ProjectiveMomentLifting.CyclicIdentity
import ProjectiveMomentLifting.Quotient
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open Quotient
variable {ι : Type*} [Fintype ι]

abbrev MatrixSpace := EuclideanSpace ℝ (Fin 3 × Fin 3)

def projector (v : Vec ℝ 3) : MatrixSpace :=
  (WithLp.equiv 2 _).symm fun ij => v ij.1 * v ij.2

theorem gram (v w : Vec ℝ 3) :
    ⟪projector v, projector w⟫ = (∑ i, v i * w i)^2 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪v i * v j, w i * w j⟫ = _
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem unit_projector {v : Vec ℝ 3} (hv : UnitVec v) : ‖projector v‖ = 1 := by
  have h := gram v v
  simp only [UnitVec, Real.norm_eq_abs, sq_abs] at hv
  rw [real_inner_self_eq_norm_sq] at h
  simp_rw [← sq, hv] at h
  nlinarith [norm_nonneg (projector v)]

def EqualMoment (a b : Law ι) (v : ι → Vec ℝ 3) : Prop :=
  ∀ i j, (∑ r, a.w r * (v r i * v r j)) = ∑ r, b.w r * (v r i * v r j)

theorem mean_eq {a b : Law ι} {v : ι → Vec ℝ 3} (h : EqualMoment a b v) :
    mean a (projector ∘ v) = mean b (projector ∘ v) := by
  ext ij
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3 × Fin 3) ij
  change L (mean a _) = L (mean b _)
  simp only [mean, map_sum, map_smul, smul_eq_mul]
  exact h ij.1 ij.2

def correlation (t : ℝ) :=
  ∑ i ∈ Finset.range 31, modeEnergy (i+2) / multiplier (i+2) * zonal (i+2) t

theorem chord_formula (t : ℝ) :
    correlation t = correlation 0 + (correlation 1 - correlation 0)*t + (-2)*defect t := by
  rw [spectral_identity]
  unfold correlation
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  ring

def kernel (v : ι → Vec ℝ 3) (i j : ι) :=
  correlation ((∑ k, v i k * v j k)^2)

theorem kernel_avg (a b : Law ι) (v : ι → Vec ℝ 3) :
    let x := projector ∘ v
    pairAvg a b (kernel v) = correlation 0 + (correlation 1 - correlation 0) *
      ⟪mean a x, mean b x⟫ + (-2) * pairAvg a b (fun i j => defect (overlap x i j)) := by
  have e : kernel v = fun i j =>
      correlation 0 + (correlation 1 - correlation 0)*overlap (projector ∘ v) i j +
      (-2)*defect (overlap (projector ∘ v) i j) := by
    funext i j
    simp only [kernel, overlap, Function.comp_apply, gram]
    exact chord_formula _
  rw [e, avg_add, avg_add, avg_mul, avg_mul, avg_const, avg_overlap]

theorem projective_ceiling (a b : Law ι) (v : ι → Vec ℝ 3)
    (hv : ∀ i, UnitVec (v i)) (h : EqualMoment a b v) :
    (pairAvg a a (kernel v) + pairAvg b b (kernel v) - 2*pairAvg a b (kernel v))/4 +
      25/16 * residual < (1972/10000:ℝ)^2 := by
  have he := mean_eq h
  have e := finite_ceiling a b (projector ∘ v) (fun i => unit_projector (hv i)) he
    (fun i j => by rw [Function.comp_apply, Function.comp_apply, gram]; positivity)
  rw [kernel_avg, kernel_avg, kernel_avg, he]
  unfold energy at e
  dsimp only at e ⊢
  linarith [residual_lt]

end ProjectiveMomentLifting.Cyclic
