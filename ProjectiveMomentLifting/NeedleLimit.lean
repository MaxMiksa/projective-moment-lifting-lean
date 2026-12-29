import ProjectiveMomentLifting.NeedleCurve

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Kernels ProjectiveModel Grouped Haar Selection
open Filter Topology
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
omit [BorelSpace E] in
theorem needle_uniform (x : X) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    TendstoUniformly (fun (k : ℕ) (y : X) => ψ (height 𝕜 (needle b c x k).val y.val))
      (fun y => ψ (height 𝕜 x.val y.val)) atTop := by
  have hu : UniformContinuousOn (fun t : ℝ => ψ (t^2)) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hψ.comp (continuous_id.pow 2)).continuousOn
  have mem (z : E) (hz : ‖z‖ = 1) (y : X) : ‖ip z y.val‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,(norm_inner_le_norm z y.val).trans_eq (by rw [hz,unit,mul_one])⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨δ,hd,hm⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [Metric.tendsto_nhds.mp (needleUnit_limit b c x) δ hd] with k hk
  intro y
  rw [height,height,needle_pair]
  apply hm _ (mem _ (unit c x) y) _ (mem _ (needleUnit_norm b c x k) y)
  rw [dist_comm,Real.dist_eq]
  refine lt_of_le_of_lt (abs_norm_sub_norm_le _ _) ?_
  rw [← inner_sub_left]
  apply lt_of_le_of_lt (norm_inner_le_norm _ _)
  rw [unit,mul_one]
  rwa [dist_eq_norm] at hk

omit [BorelSpace E] in
theorem needle_height (x : X) :
    Tendsto (fun k => height 𝕜 (needle b c x k).val x.val) atTop (𝓝 1) := by
  have h := (needle_uniform b c x continuous_id).tendsto_at x
  simpa only [id_eq,show height 𝕜 x.val x.val = 1 by
    simp [height,inner_self_eq_norm_sq_to_K,unit]] using h

theorem needle_feature (x : X) (j : Coordinates.Index p) :
    Tendsto (fun k => value (feature b c j) (needle b c x k)) atTop
      (𝓝 (value (feature b c j) x)) := by
  let f (z : X) (i : Coordinates.Index p) := value (feature b c i) z
  have innerEq (v w : X) : ∑ i, f v i*f w i = height 𝕜 v.val w.val :=
    overlap_height b c v w
  have selfEq (v : X) : ∑ i, f v i*f v i = 1 := by
    rw [innerEq]
    simp [height,inner_self_eq_norm_sq_to_K,unit]
  have bound (v : X) : (f v j-f x j)^2 ≤ 2-2*height 𝕜 v.val x.val := by
    calc
      _ ≤ ∑ i, (f v i-f x i)^2 :=
        Finset.single_le_sum (f := fun i => (f v i-f x i)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ = _ := by
        simp_rw [sub_sq,pow_two,mul_assoc]
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          selfEq,selfEq,innerEq]
        ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (needle_height b c x) (ε^2/2)
    (by positivity)] with k hk
  rw [Real.dist_eq,abs_lt] at hk
  rw [Real.dist_eq]
  change |f (needle b c x k) j - f x j| < ε
  nlinarith [bound (needle b c x k),sq_abs (f (needle b c x k) j - f x j)]
end ProjectiveMomentLifting.Moving
