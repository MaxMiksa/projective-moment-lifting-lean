import ProjectiveMomentLifting.Representation
import ProjectiveMomentLifting.SequenceSpace
import ProjectiveMomentLifting.Beta

noncomputable section
namespace ProjectiveMomentLifting.Sphere
open MeasureTheory Grouped Positive Transfer Restriction Density SequenceSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "D" => (Module.finrank 𝕜 E : ℝ)
local notation "T" => fun (x y : E) => ‖@inner 𝕜 _ _ x y‖^2

def OnSphere (f : E → ℝ) :=
  @Measurable {x : E // ‖x‖ = 1} ℝ (borel _) _ (fun x => f x)

theorem pinned_measurable {f : E → ℝ} (hf : OnSphere f) (x : E) (t : ℝ) :
    OnSphere (pin f x t) := by
  classical
  letI := borel {y : E // ‖y‖ = 1}
  letI : BorelSpace {y : E // ‖y‖ = 1} := ⟨rfl⟩
  have he : MeasurableSet {y : {y : E // ‖y‖ = 1} | y.val = x} :=
    (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  exact Measurable.ite he measurable_const hf

variable (𝕜 E) in
/-- The remaining geometric input is independent of both the error
tolerance and the data being reconstructed. -/
structure Geometry (n : ℕ) where
  ray : E → E
  section_unit : ∀ y, ‖y‖ = 1 → ‖ray y‖ = 1 ∧ ∃ z : 𝕜, ray y = z • y
  same : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ray y = ray x → ∃ z : 𝕜, x = z • y
  μ : @Measure E (borel E)
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ y ∂μ, ‖y‖ = 1
  latitude : ∀ x, ‖x‖ = 1 →
    letI := borel E
    μ.map ((T) x) = Beta.base D (1/n)
  orbit : ∀ (p : Plan), p.d = Module.finrank 𝕜 E → p.n = n → p.r = 0 →
    ∀ x, ‖x‖ = 1 → ∀ g : E → ℝ, OnSphere g → (∃ C, ∀ y, ‖y‖ = 1 → |g y| ≤ C) →
      ∃ h : ℝ → ℝ, (∫ t, t * h t ∂Beta.base D p.a) = (∫ y, (T) x y * g y ∂μ) ∧
      basisMean 𝕜 (g ∘ ray) (g (ray x) + (D-1)*h 0) ∧
      basisMean 𝕜 (g ∘ ray) (D * ∫ y, g y ∂μ) ∧
      basisMean 𝕜 (g ∘ ray) ((p.z:ℝ) * h 0 +
        p.j * ∫ t, h t ∂Beta.law (p.a+1) ((D-1)*p.a))

variable {n : ℕ}

theorem diffuse (G : Geometry 𝕜 E n) : NoAtoms G.μ := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  constructor
  intro x
  suffices ∀ᵐ y ∂G.μ, y ≠ x by
    simpa [MeasureTheory.ae_iff] using this
  by_cases hx : ‖x‖ = 1
  · have hm : Measurable ((T) x) := (continuous_const.inner continuous_id).norm.pow 2 |>.measurable
    have hs : ∀ᵐ t ∂G.μ.map ((T) x), t ∈ Set.Ioo (0:ℝ) 1 := by
      rw [G.latitude x hx]
      exact Beta.support _ _
    filter_upwards [ae_of_ae_map hm.aemeasurable hs] with y hy
    rintro rfl
    have h := hy.2
    simp [inner_self_eq_norm_sq_to_K,hx] at h
  · filter_upwards [G.support] with y hy using fun h => hx (h ▸ hy)

theorem realize [FiniteDimensional 𝕜 E] (G : Geometry 𝕜 E n)
    (hn : n = 2 ∨ n = 1) (hd : 7 ≤ Module.finrank 𝕜 E)
    {f : E → ℝ} (hf : OnSphere f) (hb : ∃ C, ∀ y, ‖y‖ = 1 → |f y| ≤ C) :
    Nonempty (Laws 𝕜 n f) := by
  haveI := G.prob
  haveI := diffuse G
  refine Representation.laws n hf hb G.support G.ray G.section_unit G.same ?_
  intro p hp hpn hr x hx
  let g := pin f (G.ray x) (f x)
  obtain ⟨C,hC⟩ := hb
  have hg (y) (hy : ‖y‖ = 1) : |g y| ≤ C := by
    unfold g pin
    split
    · exact hC x hx
    · exact hC y hy
  obtain ⟨h,hm,ha,hh,hb⟩ := G.orbit p hp hpn hr x hx g (pinned_measurable hf _ _) ⟨C,hg⟩
  have hd' : 1 < D := by exact_mod_cast (show 1 < Module.finrank 𝕜 E by omega)
  have hp' : 0 < p.a := by
    have : 0 < p.n := by omega
    unfold Plan.a
    positivity
  rw [Beta.large_group hd' hp'] at hb
  have he : (∫ t, D*t*h t ∂Beta.base D p.a) = D * (∫ y, (T) x y * g y ∂G.μ) := by
    simp_rw [mul_assoc D]
    rw [integral_const_mul, hm]
  rw [he, ← mul_assoc, mul_comm (p.j:ℝ)] at hb
  have hx' : g (G.ray x) = f x := pin_self _ _ _
  rw [hx'] at ha
  refine ⟨h 0,ha,?_,hb⟩
  simp only [one_mul]
  exact hh

variable (𝕜) in
def LocalBorel (f : E → ℝ) := ∀ V : Submodule 𝕜 E,
  FiniteDimensional 𝕜 V → OnSphere (fun y : V => f y)

variable (𝕜 E) in
def Geometries (n : ℕ) := ∀ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V →
  7 ≤ Module.finrank 𝕜 V → Module.finrank 𝕜 V % 6 = 1 → Nonempty (Geometry 𝕜 V n)

theorem finite_laws [CompleteSpace E] {f : E → ℝ} {ε : ℝ}
    (G : Geometries 𝕜 E n) (hn : n = 2 ∨ n = 1)
    (hm : LocalBorel 𝕜 f) (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass 𝕜 f ε) :
    FiniteLaws 𝕜 n f := by
  intro V hV hd hr
  obtain ⟨A⟩ := G V hV hd hr
  obtain ⟨c,hc,h⟩ := hb.frames hf V
  haveI : Nonempty (Fin (Module.finrank 𝕜 V)) := ⟨⟨0,by omega⟩⟩
  refine realize A hn hd (hm V hV) ⟨c+ε, fun y hy => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ f y.val from hf y.val hy)]
  exact frame_point_le (𝕜 := 𝕜) (f := fun y : V => f y) (Fintype.card_fin _).symm h
    (fun y h => hf y h) hy

theorem real_density (G : Geometries ℝ (Space ℝ) 2) {f : Space ℝ → ℝ} {ε : ℝ}
    (hm : LocalBorel ℝ f) (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass ℝ f ε) :
    ∃ A : Space ℝ →L[ℝ] Space ℝ, NormalDensity A ∧
      HasSum (fun i => q A (delta ℝ i)) 1 ∧ ∀ x, ‖x‖ = 1 → |f x - q A x| ≤ 7*ε := by
  obtain ⟨_,_,he⟩ := coordinate_mass hb
  obtain ⟨A,hA,h⟩ := SequenceSpace.seven ((abs_nonneg _).trans he) hf hb
    (finite_laws G (Or.inl rfl) hm hf hb)
  exact ⟨A,hA,coordinate_trace A hA,h⟩

theorem complex_density (G : Geometries ℂ (Space ℂ) 1) {f : Space ℂ → ℝ} {ε : ℝ}
    (hm : LocalBorel ℂ f) (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x) (hb : BasisMass ℂ f ε) :
    ∃ A : Space ℂ →L[ℂ] Space ℂ, NormalDensity A ∧
      HasSum (fun i => q A (delta ℂ i)) 1 ∧ ∀ x, ‖x‖ = 1 → |f x - q A x| ≤ 9*ε := by
  obtain ⟨_,_,he⟩ := coordinate_mass hb
  obtain ⟨A,hA,h⟩ := SequenceSpace.nine ((abs_nonneg _).trans he) hf hb
    (finite_laws G (Or.inr rfl) hm hf hb)
  exact ⟨A,hA,coordinate_trace A hA,h⟩

end ProjectiveMomentLifting.Sphere
