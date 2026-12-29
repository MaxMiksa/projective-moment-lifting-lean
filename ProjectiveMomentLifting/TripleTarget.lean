import ProjectiveMomentLifting.TripleFields
import ProjectiveMomentLifting.UniformDual

namespace ProjectiveMomentLifting.Triple
open MeasureTheory Simplex Haar Positive UniformFrame
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {K : ℝ}
set_option maxHeartbeats 1400000

omit [FiniteDimensional 𝕜 E] in
theorem twoSides (up : Upper 𝕜 E K) {f : E → ℝ} {C B : ℝ}
    (hf : @Measurable E ℝ (borel E) _ f) (hp : Phase f 𝕜)
    (hb : ∀ x, |f x| ≤ C) (hr : Frames 𝕜 (Fin (Module.finrank 𝕜 E)) f 0 B)
    {ι : Type} [Fintype ι] (x : ι → E) (w : ι → ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (hw : ∀ i, 0 < w i) (hm : ∑ i, w i = 1)
    (iso : ∀ y, ‖y‖ = 1 → ∑ i, w i * ‖⟪x i,y⟫_𝕜‖^2 = 1/3) :
    |3*(∑ i, w i * f (x i))| ≤ (13-4/K)*B := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have neg := up (fun x => -f x) C B ((show Measurable f from hf).neg)
    (fun z hz y => congrArg Neg.neg (hp z hz y))
    (fun y => by rw [abs_neg]; exact hb _)
    (fun u hu => by simpa only [Finset.sum_neg_distrib,sub_zero,abs_neg] using hr u hu)
    x w hx hw hm iso
  simp only [mul_neg,Finset.sum_neg_distrib] at neg
  exact abs_le.mpr ⟨by linarith,up f C B hf hp hb hr x w hx hw hm iso⟩

theorem target (b : OrthonormalBasis (Fin 3) 𝕜 E) (up : Upper 𝕜 E K) :
    Target 𝕜 E 3 (13-4/K) := by
  intro f η n v hm hp hs hη hl hv reg
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hd : Module.finrank 𝕜 E = 3 := by simpa using Module.finrank_eq_card_basis b.toBasis
  have err (u : OrthonormalBasis (Fin 3) 𝕜 E) : |(∑ i, f (u i))-1| ≤ η :=
    hl.1 ⟨u,rfl⟩
  have ub (x : E) (hx : ‖x‖ = 1) : f x ≤ 1+η := by
    obtain ⟨u,hu⟩ := Positive.basis_through (𝕜 := 𝕜) (E := E) (ι := Fin 3)
      (hd.trans (Fintype.card_fin _).symm) 0 hx
    have h := Finset.single_le_sum (f := fun j => f (u j)) (fun _ _ => hp _)
      (Finset.mem_univ (0 : Fin 3))
    simp only [hu] at h
    linarith [(abs_le.mp (err u)).2]
  let g := fun y => f y - 1/3
  have hg : Measurable g := (show Measurable f from hm).sub measurable_const
  have gb (y) : |g y| ≤ 1+η+f 0 := by
    unfold g
    rw [abs_le]
    have h : f y ≤ 1+η+f 0 := by
      by_cases hy : y = 0
      · rw [hy];linarith
      have e := ub _ (norm_smul_inv_norm (𝕜 := 𝕜) hy)
      rw [hs _ _ (inv_ne_zero (by simp [hy]))] at e
      linarith [hp 0]
    constructor <;> linarith [hp y,hp 0]
  have gp : Phase g 𝕜 := by
    intro z hz y
    unfold g
    rw [hs _ _ (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))]
  have gr : Frames 𝕜 (Fin (Module.finrank 𝕜 E)) g 0 η := by
    rw [hd]
    intro u hu
    have top := hu.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,hd])
    simpa [g,Finset.sum_sub_distrib,OrthonormalBasis.coe_mk] using
      err (OrthonormalBasis.mk hu top.ge)
  let x := fun i => (↑‖v i‖ : 𝕜)⁻¹ • v i
  let w := fun i => ‖v i‖^2 / 3
  have hx (i) : ‖x i‖ = 1 := norm_smul_inv_norm (𝕜 := 𝕜) (reg.1 i)
  have wp (i) : 0 < w i := div_pos (pow_pos (norm_pos_iff.mpr (reg.1 i)) _) (by norm_num)
  have tr := (Simplex.trace 𝕜 hv b).tsum_eq
  rw [tsum_fintype] at tr
  push_cast at tr
  have wm : ∑ i, w i = 1 := by simp only [w,← Finset.sum_div,tr];norm_num
  have iso (y) (hy : ‖y‖ = 1) : ∑ i, w i * ‖⟪x i,y⟫_𝕜‖^2 = 1/3 := by
    have eq (i) : w i * ‖⟪x i,y⟫_𝕜‖^2 = ‖⟪v i,y⟫_𝕜‖^2 / 3 := by
      have hn := norm_ne_zero_iff.mpr (reg.1 i)
      simp only [x,w,inner_smul_left,norm_mul,RCLike.norm_conj,norm_inv,
        RCLike.norm_ofReal,abs_norm]
      field_simp
      ring
    have h := (hv y).tsum_eq
    rw [tsum_fintype,hy,one_pow] at h
    simp_rw [eq,← Finset.sum_div,h]
  have h := twoSides up hg gp gb gr x w hx wp wm iso
  have eq (i) : w i * g (x i) = (‖v i‖^2*f (v i))/3 - w i*(1/3) := by
    unfold g x
    rw [hs _ _ (inv_ne_zero (by simp [reg.1 i]))]
    unfold w
    ring
  simp_rw [eq,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_mul,wm] at h
  rw [div_le_iff₀ hη]
  convert h using 2
  ring

end ProjectiveMomentLifting.Triple
