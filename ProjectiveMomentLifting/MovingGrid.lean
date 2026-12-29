import ProjectiveMomentLifting.MovingPacket
import ProjectiveMomentLifting.RadialGeometry
import ProjectiveMomentLifting.Needle

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel ProjectiveModel Grouped Haar Filter Topology Radial
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d
local notation "Q" => Kernels.momentSpace (feature b c)
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 60000

structure Grid (n : ℕ) (ψ : ℝ → ℝ) (u T m ε : ℝ) where
  k : ℕ
  x : Fin k → X
  w : Fin k → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  exactOne : ∀ y : X, (∑ i, w i * K p.d n (H y (x i))) = 1
  exactF : ∀ y : X, ∀ j, (∑ i, w i * K p.d n (H y (x i)) *
    value (feature b c j) (x i)) = value (feature b c j) y
  price : ∀ y : X, |(∑ i, w i * |K p.d n (H y (x i))|) - (T-1)| ≤ ε
  cancel : ∀ y : X, ∀ z : Y, |(∑ i, w i * K p.d n (H y (x i)) *
    (∑ l, ψ (H (x i) (ray c l z)))) - (p.d:ℝ) * u| ≤ ε
  diagonal : ∀ y : X, |(∑ i, w i * K p.d n (H y (x i)) * ψ (H y (x i))) - m| ≤ ε

private theorem isolated {Z I : Type*} [MeasurableSpace Z] (v : I → F Z)
    (y : Z) (A : Dual (F Z)) (hA : A ∈ lawspace (⊥ : Submodule ℝ (F Z)))
    (h₀ : A (one Z) = 1) (h₁ : ∀ j, A (v j) = value (v j) y) :
    (atom y).val - A ∈ lawspace (Kernels.momentSpace v) := by
  refine ⟨?_,((atom y - ⟨_,hA⟩) : lawspace (⊥ : Submodule ℝ (F Z))).property.2⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl|⟨j,rfl⟩
    · exact sub_eq_zero.mpr h₀.symm
    · exact sub_eq_zero.mpr (h₁ j).symm
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul a x _ hx => rw [map_smul,hx,smul_zero]

private theorem atomSum {Z : Type*} [MeasurableSpace Z] {k : ℕ} (x : Fin k → Z) (a : Fin k → ℝ) :
    ∑ i, a i • (atom (x i)).val ∈ lawspace (⊥ : Submodule ℝ (F Z)) := by
  let S := lawspace (⊥ : Submodule ℝ (F Z))
  exact S.sum_mem fun i _ => S.smul_mem (a i) (atom (x i)).property

namespace Grid
variable {b c} {n : ℕ} {ψ : ℝ → ℝ} {u T m ε : ℝ} (g : Grid b c n ψ u T m ε)
def coeff (y : X) (i : Fin g.k) := g.w i * K p.d n (H y (g.x i))

def L (y : X) : Dual (F X) := ∑ i, g.coeff y i • (atom (g.x i)).val

theorem at_test (y : X) (f : F X) :
    g.L y f = ∑ i, g.coeff y i * value f (g.x i) := by
  unfold L
  rw [ContinuousLinearMap.sum_apply]
  rfl

theorem annihilate (y : X) : (atom y).val - g.L y ∈ lawspace Q := by
  apply isolated (feature b c) y (g.L y) (atomSum g.x (g.coeff y))
  · rw [g.at_test]
    change (∑ i, g.coeff y i * 1) = 1
    simp only [mul_one]
    exact g.exactOne y
  · intro j
    rw [g.at_test]
    exact g.exactF y j

theorem Krep (y z : X) :
    ∑ i, g.coeff y i * K p.d n (H (g.x i) z) = K p.d n (H y z) := by
  have hh : ∑ i, g.coeff y i * H (g.x i) z = H y z := by
    simp only [H,← overlap_height b c,Kernels.overlap,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,coeff,g.exactF]
  let A := (p.d:ℝ)*(1+(p.d:ℝ)/n)
  let D := (p.d:ℝ)*(1/(n:ℝ))
  have he (v t : ℝ) : v*K p.d n t = A*(v*t) - D*v := by unfold K A D; ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,hh]
  rw [show ∑ i, g.coeff y i = 1 from g.exactOne y]
  unfold K A D
  ring

theorem reproduce (y : X) : ∑ i, g.coeff y i • g.L (g.x i) = g.L y := by
  simp only [L,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  apply congrArg (fun t : ℝ => t • (atom (g.x j)).val)
  calc
    _ = g.w j * ∑ i, g.coeff y i * K p.d n (H (g.x i) (g.x j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by rw [g.Krep];rfl

theorem L_norm (y : X) : ‖g.L y‖ ≤ T-1+ε := by
  unfold L
  refine (norm_sum_le _ _).trans ?_
  have h : (∑ i, g.w i * |K p.d n (H y (g.x i))|) ≤ T-1+ε := by
    linarith [(abs_le.mp (g.price y)).2]
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro i _
  apply (norm_smul_le (g.coeff y i) (atom (g.x i)).val).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (atom_bound _)).trans
  rw [Real.norm_eq_abs,coeff,abs_mul,abs_of_nonneg (g.pos _)]

theorem near (y : X) : Tendsto (fun l => g.L (needle b c y l)) along (𝓝 (g.L y)) := by
  refine Tendsto.mono_left ?_ along_le
  unfold L
  apply tendsto_finset_sum
  intro i _
  exact ((needle_uniform b c y (K_cont p.d n)).tendsto_at (g.x i) |>.const_mul
    (g.w i)).smul_const _
end Grid

end ProjectiveMomentLifting.Moving
