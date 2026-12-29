import ProjectiveMomentLifting.Restriction
import ProjectiveMomentLifting.Grouped
import ProjectiveMomentLifting.Density
import ProjectiveMomentLifting.Positive

noncomputable section
open MeasureTheory
namespace ProjectiveMomentLifting.Transfer
open Positive Grouped
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "N" => Fin (Module.finrank 𝕜 E)
local notation "D" => (Module.finrank 𝕜 E : ℝ)

variable (𝕜) in
def basisMean
    (g : E → ℝ) (a : ℝ) : Prop :=
  ∃ (ν : @Measure (N → E) (borel (N → E))), IsProbabilityMeasure ν ∧
    (∀ᵐ u ∂ν, Orthonormal 𝕜 u) ∧ Integrable (fun u => ∑ i, g (u i)) ν ∧
    (∫ u, ∑ i, g (u i) ∂ν) = a

theorem basisMean.bound {g : E → ℝ} {a c ε : ℝ}
    (h : basisMean 𝕜 g a) (hf : Frames 𝕜 N g c ε) : |a-c| ≤ ε := by
  letI := borel (N → E)
  obtain ⟨ν,hν,ho,hi,rfl⟩ := h
  have l := integral_mono_ae (integrable_const (μ := ν) (c-ε)) hi
    (ho.mono fun u hu => show c-ε ≤ ∑ i, g (u i) by linarith [(abs_le.mp (hf u hu)).1])
  have r := integral_mono_ae hi (integrable_const (μ := ν) (c+ε))
    (ho.mono fun u hu => show (∑ i, g (u i)) ≤ c+ε by linarith [(abs_le.mp (hf u hu)).2])
  simp [Measure.real] at l r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A measurable representative may be used in place of phase averaging:
the pin, not the choice of representative, recovers each original value. -/
def pinned (ray : E → E) (f : E → ℝ) (x y : E) :=
  pin f (ray x) (f x) (ray y)

theorem pinned_basis {ray : E → E} {f : E → ℝ} {c ε : ℝ}
    (hf : Frames 𝕜 N f c ε)
    (hs : ∀ y, ‖y‖ = 1 → ‖ray y‖ = 1 ∧ ∃ z : 𝕜, ray y = z • y)
    (hr : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ray y = ray x → ∃ z : 𝕜, x = z • y)
    {x : E} (hx : ‖x‖ = 1) : Frames 𝕜 N (pinned ray f x) c ε := by
  classical
  let R := fun y => if ray y = ray x then x else ray y
  have hr' (y : E) (hy : ‖y‖ = 1) : ‖R y‖ = 1 ∧ ∃ z : 𝕜, R y = z • y := by
    unfold R
    split
    · exact ⟨hx, hr x y hx hy ‹_›⟩
    · exact hs y hy
  have hp : pinned ray f x = f ∘ R := by
    funext y
    simp [pinned, pin, R, apply_ite f]
  rw [hp]
  intro u hu
  apply hf (R ∘ u)
  refine ⟨fun i => (hr' _ (hu.1 i)).1, ?_⟩
  intro i j hij
  obtain ⟨z,hz⟩ := (hr' _ (hu.1 i)).2
  obtain ⟨w,hw⟩ := (hr' _ (hu.1 j)).2
  simp only [Function.comp_apply, hz, hw, inner_smul_left, inner_smul_right, hu.2 hij, mul_zero]

variable (𝕜) in
/-- Analytic input on a cofinal finite-dimensional sphere. The three
basis distributions are specified only through their scalar marginals.
The reference measure is on the chosen representatives. -/
structure Laws
    (n : ℕ) (f : E → ℝ) where
  ray : E → E
  representative : ∀ y, ‖y‖ = 1 → ‖ray y‖ = 1 ∧ ∃ z : 𝕜, ray y = z • y
  same : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ray y = ray x → ∃ z : 𝕜, x = z • y
  μ : @Measure E (borel E)
  diffuse : NoAtoms μ
  A : E →L[𝕜] E
  symmetric : A.toLinearMap.IsSymmetric
  representation : ∀ x, ‖x‖ = 1 → quad A x =
    D * ((D * (1 / (n:ℝ)) + 1) * (∫ y, ‖@inner 𝕜 _ _ x y‖^2 * f y ∂μ) -
      (1 / (n:ℝ)) * (∫ y, (1:ℝ) * f y ∂μ))
  marginals : ∀ (p : Plan), p.d = Module.finrank 𝕜 E → p.n = n → p.r = 0 →
    ∀ x, ‖x‖ = 1 → ∃ eq : ℝ,
      basisMean 𝕜 (pinned ray f x) (f x + (D - 1) * eq) ∧
      basisMean 𝕜 (pinned ray f x) (D * ∫ y, (1:ℝ) * pin f (ray x) (f x) y ∂μ) ∧
      basisMean 𝕜 (pinned ray f x) ((p.z:ℝ) * eq + D * p.j *
        ∫ y, ‖@inner 𝕜 _ _ x y‖^2 * pin f (ray x) (f x) y ∂μ)

theorem scalar {a d z j L b m t c ε x : ℝ} (hl : 1 ≤ L)
    (he : L*z = d-1) (hc : L-1 = a) (hs : L*j = d*a+1)
    (hA : |x + (d-1)*b - c| ≤ ε) (hH : |d*m-c| ≤ ε)
    (hB : |z*b+d*j*t-c| ≤ ε) :
    |x - d*((d*a+1)*t-a*m)| ≤ 2*L*ε := by
  have h : x - d*((d*a+1)*t-a*m) =
      x + (d-1)*b - c + (L-1)*(d*m-c) - L*(z*b+d*j*t-c) := by
    linear_combination b * he - d*m * hc + d*t * hs
  rw [h]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hH).1 (sub_nonneg.mpr hl)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hH).2 (sub_nonneg.mpr hl)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hB).1 (zero_le_one.trans hl)
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hB).2 (zero_le_one.trans hl)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hA).1], by linarith [(abs_le.mp hA).2]⟩

theorem projection {n : ℕ} {f : E → ℝ} {c ε : ℝ} (M : Laws 𝕜 n f)
    (hn : n = 2 ∨ n = 1) (hd : 7 ≤ Module.finrank 𝕜 E)
    (hm : Module.finrank 𝕜 E % 6 = 1) (hf : Frames 𝕜 N f c ε) :
    ∀ x, ‖x‖ = 1 → |f x - quad M.A x| ≤ 2*(1+1/(n:ℝ))*ε := by
  letI := borel E
  letI : NoAtoms M.μ := M.diffuse
  let p : Plan := ⟨Module.finrank 𝕜 E, n, by omega⟩
  obtain ⟨hr,hL⟩ := p.cofinal (Module.finrank 𝕜 E / 6) (by dsimp [p]; omega)
  have hj := p.coefficients.2
  simp only [hr, Nat.cast_zero, zero_div, sub_zero] at hj
  intro x hx
  obtain ⟨b,ha,hh,hb⟩ := M.marginals p rfl rfl hr x hx
  have hg := pinned_basis hf M.representative M.same hx
  rw [pin_integral] at hh hb
  rw [M.representation _ hx]
  suffices |f x - D * ((D * (1 / (n:ℝ)) + 1) * (∫ y, ‖@inner 𝕜 _ _ x y‖^2 * f y ∂M.μ) -
      (1 / (n:ℝ)) * (∫ y, (1:ℝ) * f y ∂M.μ))| ≤ 2*p.L*ε by
    rw [hL] at this
    exact this
  exact scalar p.bounds.1 p.equator (show p.L-1 = p.a by linarith) hj
    (ha.bound hg) (hh.bound hg) (hb.bound hg)

variable (𝕜) in
def FiniteLaws (n : ℕ) (f : E → ℝ) : Prop :=
  ∀ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V →
    7 ≤ Module.finrank 𝕜 V → Module.finrank 𝕜 V % 6 = 1 →
      Nonempty (Laws 𝕜 n (fun y : V => f y))

open Density Restriction

theorem normal [CompleteSpace E] {n : ℕ} {f : E → ℝ} {ε : ℝ}
    (hi : ¬ FiniteDimensional 𝕜 E) (hn : n = 2 ∨ n = 1)
    (he : 0 ≤ ε) (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hb : BasisMass 𝕜 f ε) (laws : FiniteLaws 𝕜 n f) :
    ∃ T : E →L[𝕜] E, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ (2*(2*(1+1/(n:ℝ)))+1)*ε := by
  refine density hi he ?_ ?_
  · intro h
    obtain ⟨ι,b,ho,_,hm⟩ := hb.exists_hasSum_one h
    exact fullMass_of_hasSum ho hm
  · apply cofinal_localApprox hi hf
    intro V hV hd hm
    obtain ⟨M⟩ := laws V hV hd hm
    obtain ⟨c,hc,hfr⟩ := hb.frames hf V
    exact ⟨c,hc,hfr,M.A,M.symmetric,projection M hn hd hm hfr⟩

theorem seven {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {ε : ℝ} (hi : ¬ FiniteDimensional ℝ H)
    (he : 0 ≤ ε) (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hb : BasisMass ℝ f ε) (laws : FiniteLaws ℝ 2 f) :
    ∃ T : H →L[ℝ] H, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ 7*ε := by
  convert normal hi (Or.inl rfl) he hf hb laws using 1
  norm_num

theorem nine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : H → ℝ} {ε : ℝ} (hi : ¬ FiniteDimensional ℂ H)
    (he : 0 ≤ ε) (hf : ∀ x, ‖x‖ = 1 → 0 ≤ f x)
    (hb : BasisMass ℂ f ε) (laws : FiniteLaws ℂ 1 f) :
    ∃ T : H →L[ℂ] H, NormalDensity T ∧
      ∀ x, ‖x‖ = 1 → |f x - q T x| ≤ 9*ε := by
  convert normal hi (Or.inr rfl) he hf hb laws using 1
  norm_num

end ProjectiveMomentLifting.Transfer
