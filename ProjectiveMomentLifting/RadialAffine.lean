import ProjectiveMomentLifting.RadialGeometry
import ProjectiveMomentLifting.RadialNet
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

omit [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
lemma meridian_pair (y w x : E) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    height 𝕜 (meridian 𝕜 y w t) x + height 𝕜 (meridian 𝕜 y (-w) t) x =
      2*(t*height 𝕜 y x + (1-t)*height 𝕜 w x) := by
  have e := parallelogram_law_with_norm 𝕜 ((Real.sqrt t : 𝕜)*ip x y)
    ((Real.sqrt (1-t) : 𝕜)*ip x w)
  simp only [← sq] at e
  simp only [height,norm_inner_symm _ x,meridian,inner_add_right,inner_smul_right,
    inner_neg_right,mul_neg,← sub_eq_add_neg]
  rw [e,norm_mul,norm_mul,mul_pow,mul_pow,RCLike.norm_ofReal,RCLike.norm_ofReal,
    sq_abs,sq_abs,Real.sq_sqrt ht.1,Real.sq_sqrt (sub_nonneg.mpr ht.2)]

omit [BorelSpace E] in
lemma affine_J {f : ℝ → ℝ} (hf : Continuous f) {y w z : E}
    (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (ho : ip y w = 0) (hz : ‖z‖ = 1) :
    J c f id y z = height 𝕜 y z * J c f id y y +
      (1-height 𝕜 y z) * J c f id y w := by
  let t := height 𝕜 y z
  have ht := height_mem (𝕜 := 𝕜) hy hz
  let v := meridian 𝕜 y w t
  let r := meridian 𝕜 y (-w) t
  have a := meridian_spec hy hw ho ht
  have d := meridian_spec (𝕜 := 𝕜) hy ((norm_neg w).trans hw) (by rw [inner_neg_right,ho,neg_zero]) ht
  have av : J c f id y v = J c f id y z := parallel_J c _ _ y (a.1.trans hz.symm) a.2
  have ar : J c f id y r = J c f id y z := parallel_J c _ _ y (d.1.trans hz.symm) d.2
  let F (q : E) (u : G) := f (h c y u)*h c q u
  have hi (q : E) : Integrable (F q) (uniform G) :=
    int_cont _ ((hf.comp (h_cont c y)).mul (h_cont c q))
  have l : J c f id y v + J c f id y r = 2*(t*J c f id y y + (1-t)*J c f id y w) := by
    change (∫ u, F v u ∂uniform G) + (∫ u, F r u ∂uniform G) =
      2*(t*(∫ u, F y u ∂uniform G)+(1-t)*(∫ u, F w u ∂uniform G))
    rw [← integral_add (hi v) (hi r),← integral_const_mul t,← integral_const_mul (1-t),
      ← integral_add ((hi y).const_mul t) ((hi w).const_mul (1-t)),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [F,h,v,r,← mul_add]
    rw [meridian_pair y w _ ht]
    ring
  rw [av,ar] at l
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((two_mul _).trans l)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
lemma frame_height (a : OrthonormalBasis (Fin p.d) 𝕜 E) {x : E} (hx : ‖x‖ = 1) :
    ∑ i, height 𝕜 (a i) x = 1 := by
  rw [show (∑ i, height 𝕜 (a i) x) = ‖x‖^2 from a.sum_sq_norm_inner x,hx,one_pow]

omit [BorelSpace E] in
lemma trace_J {f : ℝ → ℝ} (hf : Continuous f) (y : E) :
    ∑ i, J c f id y (b i) = ∫ u : G, f (h c y u) ∂uniform G := by
  unfold J
  simp only [id_eq]
  rw [← integral_finset_sum (f := fun i u => f (h c y u)*h c (b i) u) _ (fun i _ =>
    int_cont _ ((hf.comp (h_cont c y)).mul (h_cont c (b i))))]
  apply integral_congr_ae
  filter_upwards with u
  rw [← Finset.mul_sum,show ∑ i, h c (b i) u = 1 from frame_height b (sample_unit c u),mul_one]
