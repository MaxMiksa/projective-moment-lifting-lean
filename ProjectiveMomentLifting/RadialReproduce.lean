import ProjectiveMomentLifting.RadialAffine
noncomputable section
namespace ProjectiveMomentLifting.Radial
open MeasureTheory Haar Grouped ProjectiveModel Borel
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
local notation "G" => unitary (E →L[𝕜] E)
local notation "ip" => @inner 𝕜 E _

lemma dim_gt (p : Plan) : 1 < (p.d:ℝ) := by
  exact_mod_cast (show 1 < p.d by have := p.valid; omega)

lemma moments (p : Plan) {n : ℕ} (hn : n = 1 ∨ n = 2) :
    (∫ t, K p.d n t ∂Beta.base p.d (1/(n:ℝ))) = 1 ∧
    (∫ t, K p.d n t*t ∂Beta.base p.d (1/(n:ℝ))) = 1 := by
  have a := Beta.kernel_moments (dim_gt p) (show 0 < 1/(n:ℝ) by
    have : 0 < n := by omega
    positivity)
  have e : K p.d n = Beta.K p.d (1/(n:ℝ)) := by
    funext t; unfold K Beta.K; ring
  rw [e]
  exact ⟨a.1,by simpa only [mul_comm _ (Beta.K _ _ _)] using a.2.1⟩

include b in
theorem reproduce {n : ℕ} (hn : n = 1 ∨ n = 2)
    (shape : GammaRatio.shape 𝕜 = 1/(n:ℝ)) {y z : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    J c (K p.d n) id y z = height 𝕜 y z := by
  have hd : 2 ≤ Module.finrank 𝕜 E := by
    rw [← Concrete.dimension b]; have := p.valid; omega
  obtain ⟨w,hw,ho⟩ := OrbitLaw.perpendicular hd hy
  have diag : J c (K p.d n) id y y = 1 :=
    (marginal b c shape hy ((K_cont p.d n).mul continuous_id)).trans (moments p hn).2
  have tr := (trace_J b c (K_cont p.d n) y).trans
    ((marginal b c shape hy (K_cont p.d n)).trans (moments p hn).1)
  have aff (x : E) (hx : ‖x‖ = 1) := affine_J c (K_cont p.d n) hy hw ho hx
  have a : ∑ i, height 𝕜 y (b i) = 1 := by
    simp_rw [height_symm y]
    exact frame_height b hy
  simp_rw [fun i => aff (b i) (b.norm_eq_one i),diag,mul_one] at tr
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,a,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at tr
  have zero : J c (K p.d n) id y w = 0 := by
    apply (mul_eq_zero.mp (show ((p.d:ℝ)-1)*J c (K p.d n) id y w = 0 by linarith)).resolve_left
    exact (sub_pos.mpr (dim_gt p)).ne'
  rw [aff z hz,diag,zero,mul_zero,add_zero,mul_one]

include b in
theorem trace_exchange {n : ℕ} (shape : GammaRatio.shape 𝕜 = 1/(n:ℝ))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {y : E} (hy : ‖y‖ = 1) (z : Y) :
    ∑ i, J c (K p.d n) ψ y (z.val i) =
      (p.d:ℝ) * ∫ t, ψ t ∂Beta.base p.d (1/(n:ℝ)) := by
  letI : Nonempty (Fin p.d) := ⟨⟨0,by have := p.valid; omega⟩⟩
  have hs := z.property.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,Concrete.dimension b])
  let a := OrthonormalBasis.mk z.property hs.ge
  have ea : ⇑a = z.val := OrthonormalBasis.coe_mk _ _
  simp_rw [fun i => exchange c (K p.d n) ψ (hy.trans (z.property.1 i).symm)]
  rw [← marginal b c shape hy hψ,← integral_const_mul]
  unfold J
  rw [← integral_finset_sum (f := fun i u => K p.d n (h c (z.val i) u)*ψ (h c y u)) _ (fun i _ => int_cont _
    (((K_cont p.d n).comp (h_cont c (z.val i))).mul (hψ.comp (h_cont c y))))]
  apply integral_congr_ae
  filter_upwards with u
  have e : ∑ i, h c (z.val i) u = 1 := by
    rw [← ea]
    exact frame_height a (sample_unit c u)
  rw [← Finset.sum_mul]
  simp only [K,← Finset.mul_sum,Finset.sum_sub_distrib,e,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
