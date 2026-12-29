import ProjectiveMomentLifting.MovingTests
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
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 220000

namespace Params
variable {ψ : ℝ → ℝ} {u a T r : ℝ} (h : Params p.d ψ u a T r)

def masked (x : X) : Set Y := {y | ∃ i, H x (ray c i y) = 0}

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem measurable_mask (x : X) : MeasurableSet (masked (p := p) c x) := by
  rw [masked,Set.setOf_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_eq_fun
    ((measH c x).comp (ray_meas c i)) measurable_const

def sing (x : X) : F Y :=
  off (masked c x)ᶜ (measurable_mask c x).compl (score c (h.probe c x))

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem sing_eval (x : X) (y : Y) :
    value (h.sing c x) y = (masked c x).indicator (value (score c (h.probe c x))) y := by
  rw [sing,off_apply,compl_compl]

include b in
theorem sing_bound (x : X) (y : Y) : |value (h.sing c x) y| ≤ 1 := by
  rw [sing_eval]
  by_cases hy : y ∈ masked c x
  · rw [Set.indicator_of_mem hy,score,Kernels.sumMap_eval]
    simp only [eval_probe]
    exact spike_bound h.shape h.lo h.hi h.pos h.cases _ (fun _ => sq_nonneg _) (weights b c x y) hy
  · rw [Set.indicator_of_not_mem hy,abs_zero]; exact zero_le_one

include b in
theorem identity_test (x : X) :
    T • h.sing c x + off (masked c x) (measurable_mask c x) (h.raw c x (p.d*u)) =
      T • score c (h.probe c x) := by
  apply Borel.ext
  intro y
  change T * value (h.sing c x) y + value (off _ _ _) y = T * value _ y
  rw [sing_eval,off_apply]
  by_cases hy : y ∈ masked c x
  · simp [hy]
  rw [Set.indicator_of_not_mem hy,mul_zero,zero_add,
    Set.indicator_of_mem (Set.mem_compl hy),h.eval_raw,score,Kernels.sumMap_eval,Finset.mul_sum]
  have hz (i) : H x (ray c i y) ≠ 0 := fun e => hy ⟨i,e⟩
  have ho (i) : H x (ray c i y) ≠ 1 := by
    intro hi
    haveI : Nontrivial (Fin p.d) := Fin.nontrivial_iff_two_le.mpr (by have := p.valid;omega)
    obtain ⟨l,hl⟩ := exists_ne i
    exact hz l ((spike_sum (valid p) _ (fun _ => sq_nonneg _) (weights b c x y) i hi).2 l hl)
  simp only [h.prices c x _ (hz _) (ho _),← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem uni {Z : Type*} [MeasurableSpace Z] (f : ℕ → F Z) (v : F Z)
    (h : TendstoUniformly (fun i y => value (f i) y) (value v) atTop) :
    Tendsto f atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [(Metric.tendstoUniformly_iff.mp h) (δ/2) (by positivity)] with i hi
  refine lt_of_le_of_lt ?_ (half_lt_self hd)
  change dist (f i) v ≤ _
  refine (dist_eq_norm (f i) v).trans_le ?_
  apply uniform_bound _ (by positivity)
  intro y
  have h' := hi y
  rw [dist_comm,dist_eq_norm] at h'
  exact h'.le

include b in
theorem raw_lim (x : X) (t : ℝ) :
    Tendsto (fun i => h.raw c (needle b c x i) t) along (𝓝 (h.raw c x t)) := by
  apply Tendsto.mono_left _ along_le
  apply uni
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hd
  have hp : 0 < (p.d:ℝ) := by exact_mod_cast (show 0 < p.d by have := p.valid;omega)
  filter_upwards [(Metric.tendstoUniformly_iff.mp
    (needle_uniform b c x h.shape.continuous)) (δ/(2*p.d)) (by positivity)] with i hi
  intro y
  simp only [h.eval_raw,Real.dist_eq,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
    ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) h.small) ?_
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => δ/(2*p.d))
    (fun j _ => (Real.dist_eq _ _ ▸ (hi (ray c j y)).le))) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hp hd]

end Params

end ProjectiveMomentLifting.Moving
