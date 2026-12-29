import ProjectiveMomentLifting.TripleEmbedding
import ProjectiveMomentLifting.TripleCompression
import ProjectiveMomentLifting.TripleGeometry

namespace ProjectiveMomentLifting.Triple
open Finset
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]
variable (b : OrthonormalBasis (Fin 3) 𝕜 E)
set_option maxHeartbeats 1200000

include b in
theorem charge {g : E → ℝ} {B D c : ℝ}
    (hr : ∀ u : OrthonormalBasis (Fin 3) 𝕜 E, |∑ i, g (u i)| ≤ B)
    (hl : ∀ x, ‖x‖ = 1 → -5*B/3-(c+1/3)*D ≤ g x)
    {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : ‖⟪x,y⟫_𝕜‖^2 + ‖⟪y,z⟫_𝕜‖^2 + ‖⟪x,z⟫_𝕜‖^2 ≤ 3/4) :
    4*B-(2+3*c)*D ≤ (13*B/3-D/3-g x)+(13*B/3-D/3-g y)+(13*B/3-D/3-g z) := by
  have pair (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫_𝕜 = 0) :
      g u + g v ≤ B + 5*B/3+(c+1/3)*D := by
    obtain ⟨T,tu,tv,_⟩ := transport ((b.norm_eq_one 0).trans hu.symm)
      ((b.norm_eq_one 1).trans hv.symm) (rfl : ‖(0:E)‖ = ‖(0:E)‖)
      ((b.inner_eq_zero (by decide : (0:Fin 3) ≠ 1)).trans ho.symm)
      (by simp) (by simp)
    have e := (abs_le.mp (hr (b.map T))).2
    rw [Fin.sum_univ_three] at e
    simp only [OrthonormalBasis.map_apply,tu,tv] at e
    linarith [hl (T (b 2)) (by simp)]
  obtain ⟨u,ux,uy,uz⟩ := transversal b hx hy hz h
  have e := (abs_le.mp (hr u)).1
  rw [Fin.sum_univ_three] at e
  linarith [pair _ _ (u.norm_eq_one _) hx ux,pair _ _ (u.norm_eq_one _) hy uy,
    pair _ _ (u.norm_eq_one _) hz uz]

include b in
theorem finite {ι : Type} [Fintype ι] (x : ι → E) (w : ι → ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (hw : ∀ i, 0 < w i) (hm : ∑ i, w i = 1)
    (iso : ∀ y, ‖y‖ = 1 → ∑ i, w i * ‖⟪x i,y⟫_𝕜‖^2 = 1/3)
    {g : E → ℝ} {B D c : ℝ}
    (hr : ∀ u : OrthonormalBasis (Fin 3) 𝕜 E, |∑ i, g (u i)| ≤ B)
    (hl : ∀ x, ‖x‖ = 1 → -5*B/3-(c+1/3)*D ≤ g x)
    (hu : ∀ x, ‖x‖ = 1 → g x ≤ 13*B/3-D/3) :
    4*B-(2+3*c)*D ≤ 18*(13*B/3-D/3-∑ i, w i * g (x i)) := by
  let P := fun i => atom b (x i)
  let M := ∑ i, w i • P i
  let e := fun i => 13*B/3-D/3-g (x i)
  let t := fun i j => ‖⟪x i,x j⟫_𝕜‖^2
  have row (i) : ⟪M,P i⟫_ℝ = 1/3 := by
    unfold M P
    simp only [sum_inner,real_inner_smul_left,atom_dot]
    exact iso _ (hx i)
  have mm : ⟪M,M⟫_ℝ = 1/3 := by
    conv_lhs => arg 2; unfold M
    simp only [inner_sum,real_inner_smul_right,row,← sum_mul,hm,one_mul]
  have ip (i j) : ⟪P i-M,P j-M⟫_ℝ = t i j - 1/3 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,row,mm,← real_inner_comm (P i) M,row]
    unfold P t
    rw [atom_dot]
    ring
  have diag (i) : t i i = 1 := by
    simp [t,inner_self_eq_norm_sq_to_K,hx]
  have avg : ∑ i, w i * e i = 13*B/3-D/3-∑ i, w i * g (x i) := by
    simp only [e,mul_sub,sum_sub_distrib,← sum_mul,hm,one_mul]
  rw [← avg]
  suffices (4*B-(2+3*c)*D)/18 ≤ ∑ i, w i * e i by linarith
  refine compress P M e _ row ?_ univ w (fun i _ => hw i) hm rfl
  intro s q hn hp hq eq
  have n : s.card ≤ 9 := by simpa [Space,finrank_euclideanSpace] using hn
  have zero : ∑ i ∈ s, q i • (P i-M) = 0 := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,eq,hq,one_smul,sub_self]
  have h := discount (P := fun i => P i-M) ip (fun _ _ => sq_nonneg _) diag
    (e := e) (fun i => sub_nonneg.mpr (hu _ (hx i)))
    (fun i j k h => charge b hr hl (hx i) (hx j) (hx k) h) s q n hp hq zero
  linarith

end ProjectiveMomentLifting.Triple
