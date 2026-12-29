import ProjectiveMomentLifting.PlaneMomentsRotation

noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open MeasureTheory Haar HighOrder HigherLift
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "ip" => @inner 𝕜 E _

variable (𝕜) in
def point (x w : E) (s : ℝ) :=
  (Real.cos s : 𝕜) • x + (Real.sin s : 𝕜) • w

variable (𝕜) in
def speed (x w : E) (s : ℝ) :=
  (Real.cos s : 𝕜) • w - (Real.sin s : 𝕜) • x

variable (𝕜) in
theorem segment_deriv (x w r : E) (θ t : ℝ) (i : ℕ) :
    HasDerivAt (fun s => height 𝕜 r (point 𝕜 x w (s*θ)) ^ i)
      (θ*(2*i)*slope 𝕜 i (point 𝕜 x w (t*θ)) (speed 𝕜 x w (t*θ)) r) t := by
  have h := (hasDerivAt_id' t).mul_const θ
  have ht := (h.cos.smul_const (ip r x)).add (h.sin.smul_const (ip r w))
  let g s := point 𝕜 x w (s*θ)
  let v := speed 𝕜 x w (t*θ)
  have hh : HasDerivAt (fun s => ip r (g s)) (θ • ip r v) t := by
    simp only [g,v,point,speed,inner_add_right,inner_sub_right,inner_smul_right,
      RCLike.real_smul_eq_coe_mul] at ht ⊢
    convert ht using 1
    push_cast
    ring
  have he := (HasDerivAt.norm_sq (F := 𝕜) hh).pow i
  rw [real_inner_smul_right,show @inner ℝ 𝕜 _ (ip r (g t)) (ip r v) =
    RCLike.re (starRingEnd 𝕜 (ip r (g t)) * ip r v) by rw [mul_comm]; rfl,← pow_mul] at he
  change HasDerivAt (fun s => (‖ip r (g s)‖ ^ 2) ^ i)
    (θ*(2*i)*slope 𝕜 i (g t) v r) t
  unfold slope
  convert he using 1
  ring

variable [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]

omit [MeasurableSpace E] [BorelSpace E] in
theorem slope_cont (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (i : ℕ) :
    Continuous (fun z : (E × E) × E => slope 𝕜 i z.1.1 z.1.2 z.2) := by
  unfold slope
  exact ((continuous_snd.inner continuous_fst.fst).norm.pow _).mul
    (RCLike.continuous_re.comp ((continuous_snd.inner continuous_fst.fst).star.mul
      (continuous_snd.inner continuous_fst.snd)))

theorem velocity_cont (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) (i : ℕ) :
    Continuous (velocity 𝕜 μ i) := by
  letI := FiniteDimensional.proper 𝕜 E
  have h := continuous_parametric_integral_of_continuous
    (μ := μ) (f := fun z : E × E => fun x => slope 𝕜 i z.1 z.2 x)
    (slope_cont 𝕜 i) (isCompact_sphere (0:E) 1)
  have he : ∀ᵐ x ∂μ, x ∈ Metric.sphere (0:E) 1 := by simpa using hs
  rw [Measure.restrict_eq_self_of_ae_mem he] at h
  exact h

end ProjectiveMomentLifting.PlaneMoments
