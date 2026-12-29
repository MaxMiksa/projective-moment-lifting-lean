import ProjectiveMomentLifting.OrbitLaw
import ProjectiveMomentLifting.Kernels

noncomputable section
namespace ProjectiveMomentLifting.Pointwise
open MeasureTheory Haar OrbitLaw Positive Transfer Grouped
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
local notation "N" => Fin (Module.finrank 𝕜 E)
local notation "ip" => @inner 𝕜 E _

theorem scalar (p : Plan) {s t m b B : ℝ}
    (ha : |s + ((p.d:ℝ)-1)*b| ≤ B)
    (hB : |(p.z:ℝ)*b + p.d*(p.j*t+(p.r/((p.d:ℝ)-1))*(m-t))| ≤ B)
    (hH : |(p.d:ℝ)*m| ≤ B) :
    |s - (p.d:ℝ)*(((p.d:ℝ)*p.a+1)*t-p.a*m)| ≤ 2*p.L*B := by
  have eq : s - (p.d:ℝ)*(((p.d:ℝ)*p.a+1)*t-p.a*m) =
      s + ((p.d:ℝ)-1)*b - p.L*((p.z:ℝ)*b + p.d*(p.j*t+(p.r/((p.d:ℝ)-1))*(m-t))) +
        (p.L-1)*(p.d*m) := by
    linear_combination b*p.equator - p.d*m*p.coefficients.1 + (p.d:ℝ)*t*p.coefficients.2
  rw [eq]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hH).1 (sub_nonneg.mpr p.bounds.1)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hH).2 (sub_nonneg.mpr p.bounds.1)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hB).1 (zero_le_one.trans p.bounds.1)
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hB).2 (zero_le_one.trans p.bounds.1)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp ha).2]⟩

section Borel
variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 700000 in
theorem projection (hd : p.d = Module.finrank 𝕜 E)
    {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (hl : (sphere 𝕜 a).map (height 𝕜 a) = Beta.base p.d p.a)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C B : ℝ} (hb : ∀ y, |f y| ≤ C)
    (hr : Frames 𝕜 N f 0 B) :
    |f x - (p.d:ℝ)*(((p.d:ℝ)*p.a+1)*(∫ y, height 𝕜 x y * f y ∂sphere 𝕜 a) -
      p.a*(∫ y, f y ∂sphere 𝕜 a))| ≤ 2*p.L*B := by
  have hv := p.valid
  obtain ⟨w,hw,ho⟩ := perpendicular (by omega : 2 ≤ Module.finrank 𝕜 E) hx
  have he := (one_axis ha hx).trans hl
  have hm := disintegrate hx hw ho ha hp hf hb (b := fun _ => (1:ℝ)) measurable_const
    (B := 1) (fun _ _ => by norm_num)
  have ht := disintegrate hx hw ho ha hp hf hb (b := fun t => t) measurable_id
    (B := 1) (fun t h => by rw [abs_of_nonneg h.1]; exact h.2)
  rw [he] at ht hm
  simp only [one_mul] at hm
  have h₁ := (axis_basis hx hw ho hp hf hb ⟨0,by omega⟩).bound hr
  have h₂ := (grouped_remainder hx hw ho hp hf hb p hd).bound hr
  have h₃ := (haar_basis ha hf hb).bound hr
  simp only [sub_zero,← hd] at h₁ h₂ h₃
  rw [Kernels.tilted p (profile_measurable x w hf) C (fun t _ => profile_bound x w hb t),
    hm,ht] at h₂
  exact scalar p h₁ h₂ h₃

end Borel

set_option maxHeartbeats 900000 in
theorem unpinned (hd : p.d = Module.finrank 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = p.a) {f : E → ℝ} (hf : Sphere.OnSphere f)
    {C B : ℝ} (hb : ∀ y, ‖y‖ = 1 → |f y| ≤ C) (hr : Frames 𝕜 N f 0 B) :
    letI := borel E
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, ‖y‖ = 1) ∧
      |(p.d:ℝ)*(∫ y, f y ∂μ)| ≤ B ∧
      ∀ x, ‖x‖ = 1 → |f x - (p.d:ℝ)*(((p.d:ℝ)*p.a+1)*(∫ y, height 𝕜 x y * f y ∂μ) -
        p.a*(∫ y, f y ∂μ))| ≤ 2*p.L*B := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hv := p.valid
  letI := FiniteDimensional.proper 𝕜 E
  have h₂ : 2 ≤ Module.finrank 𝕜 E := by omega
  obtain ⟨a,ha,hl⟩ := Dirichlet.axis (𝕜 := 𝕜) h₂ (n := p.n) hn
  rw [← hd] at hl
  obtain ⟨r,hm,hu,hs,hp⟩ := ray_section (𝕜 := 𝕜) ha
  let μ := sphere 𝕜 a
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = 1 := support ha
  have hir : ∀ᵐ y ∂μ.map r, r y = y := by
    apply (ae_map_iff hm.aemeasurable (show MeasurableSet {y | r y = y} from
      measurableSet_eq_fun hm measurable_id)).mpr
    filter_upwards [hμ] with y hy
    obtain ⟨z,hz,he⟩ := hs y hy
    exact (congrArg r he).trans (hp z hz y)
  have hj : AEStronglyMeasurable f (μ.map r) :=
    (section_integrand hm hu hf).aestronglyMeasurable.congr (hir.mono fun y hy => congrArg f hy)
  have rep (y : E) (hy : ‖y‖ = 1) : ‖r y‖ = 1 ∧ ∃ z : 𝕜, r y = z • y := by
    obtain ⟨z,_,he⟩ := hs y hy
    exact ⟨hu _,z,he⟩
  have same (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : r y = r x) :
      ∃ z : 𝕜, x = z • y := by
    obtain ⟨c,hc,hc'⟩ := hs x hx
    obtain ⟨d,_,hd'⟩ := hs y hy
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    exact ⟨c⁻¹*d,by rw [mul_smul,← hd',he,hc',inv_smul_smul₀ hc0]⟩
  refine ⟨μ.map r,isProbabilityMeasure_map hm.aemeasurable,
    hir.mono (fun y hy => hy ▸ hu y),?_,?_⟩
  · have h : Frames 𝕜 N (f ∘ r) 0 B := by
      intro u hh
      apply hr (r ∘ u)
      refine ⟨fun i => hu _,?_⟩
      intro i j hij
      obtain ⟨c,hc⟩ := (rep _ (hh.1 i)).2
      obtain ⟨d,hd'⟩ := (rep _ (hh.1 j)).2
      simp only [Function.comp_apply,hc,hd',inner_smul_left,inner_smul_right,hh.2 hij,mul_zero]
    rw [integral_map hm.aemeasurable hj]
    have ht := (haar_basis ha (section_integrand hm hu hf) (fun y => hb _ (hu y))).bound h
    rw [sub_zero,← hd] at ht
    exact ht
  · intro x hx
    let g := pinned r f x
    have hg : Measurable g := section_integrand hm hu (Sphere.pinned_measurable hf _ _)
    have hg' : Phase g 𝕜 := fun z hz y => congrArg (pin f (r x) (f x)) (hp z hz y)
    have hC (y) : |g y| ≤ C := by
      unfold g pinned pin
      split
      · exact hb x hx
      · exact hb _ (hu _)
    have h := projection hd ha hx hl hg' hg hC (pinned_basis hr rep same hx)
    have hs' : ∀ᵐ t ∂μ.map (height 𝕜 x), t ∈ Set.Ioo (0:ℝ) 1 := by
      rw [show μ.map (height 𝕜 x) = _ from (one_axis ha hx).trans hl]
      exact Beta.support _ _
    have heg : ∀ᵐ y ∂μ, g y = f (r y) := by
      filter_upwards [hμ,ae_of_ae_map (height_cont x).measurable.aemeasurable hs'] with y hy ht
      have hne : r y ≠ r x := by
        intro he
        have he' := section_height hs x hy
        rw [he,section_height hs x hx] at he'
        have h1 := ht.2
        rw [← he'] at h1
        simp [height,inner_self_eq_norm_sq_to_K,hx] at h1
      simp [g,pinned,pin,hne]
    have hm' : AEStronglyMeasurable (fun y => height 𝕜 x y * f y) (μ.map r) :=
      (height_cont x).measurable.aestronglyMeasurable.mul hj
    rw [integral_map hm.aemeasurable hj,integral_map hm.aemeasurable hm',
      ← integral_congr_ae heg,show (∫ y, height 𝕜 x (r y)*f (r y) ∂μ) =
        ∫ y, height 𝕜 x y*g y ∂μ by
          apply integral_congr_ae
          filter_upwards [hμ,heg] with y hy hgy
          rw [section_height hs x hy,hgy]]
    simpa only [g,pinned,pin_self] using h

end ProjectiveMomentLifting.Pointwise
