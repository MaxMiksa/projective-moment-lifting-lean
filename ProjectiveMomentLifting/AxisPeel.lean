import ProjectiveMomentLifting.AxisSingle
open scoped InnerProductSpace ComplexConjugate
open Module Submodule
namespace ProjectiveMomentLifting.Axis
noncomputable section
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {F : E → ℝ} {H W : Submodule 𝕜 E} {δ : ℝ}

def Removes (F : E → ℝ) (U W : Submodule 𝕜 E) (δ c : ℝ) : Prop :=
  ∃ T L : E →L[𝕜] E, ∀ x ∈ U, L x ∈ U ⊓ Wᗮ ∧ ‖L x‖ ≤ ‖x‖ ∧
    |F x - value T x - F (L x)| + δ * ‖L x‖ ^ 2 ≤ c * δ * ‖x‖ ^ 2

def Stage (F : E → ℝ) (H : Submodule 𝕜 E) (δ : ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∀ U W : Submodule 𝕜 E, U ≤ H → W ≤ U → finrank 𝕜 W = n → Removes F U W δ c

theorem initial : Stage F H δ 0 1 := by
  intro U W _ _ hw
  have hw0 : W = ⊥ := Submodule.finrank_eq_zero.mp hw
  subst W
  refine ⟨0,ContinuousLinearMap.id 𝕜 E,fun x hx => ?_⟩
  simp [value,hx]

theorem advance (hH : 3 ≤ finrank 𝕜 H)
    (hd : 0 ≤ δ)
    (hb : ∃ C : ℝ, ∀ x : E, |F x| ≤ C * ‖x‖ ^ 2)
    (hf : ∀ V : Submodule 𝕜 E, V ≤ H → finrank 𝕜 V = 3 →
      ∃ T : E →L[𝕜] E, ∀ x ∈ V, |F x - value T x| ≤ δ * ‖x‖ ^ 2)
    {n : ℕ} {b c : ℝ} (hc : Transition b c) (ih : Stage F H δ n b) :
    Stage F H δ (n + 1) c := by
  intro U W hu hw hn
  obtain ⟨e,hew,he⟩ := unit (W := W) (by omega)
  obtain ⟨T,ht⟩ := single he (hw hew) hu hH hd hb hf hc
  have hdim := tail_size he hew
  obtain ⟨S,L,hs⟩ := ih (tail U e) (tail W e) (le_trans inf_le_right hu)
    (inf_le_inf_left _ hw) (by omega)
  letI : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let R := residual 𝕜 e
  refine ⟨T + (ContinuousLinearMap.adjoint R).comp (S.comp R),L.comp R,fun x hx => ?_⟩
  obtain ⟨hx',hnx,h1⟩ := ht x hx
  obtain ⟨hmem,hnl,h2⟩ := hs _ hx'
  refine ⟨tail_combine he hew hmem,hnl.trans hnx,?_⟩
  have hv : value (T + (ContinuousLinearMap.adjoint R).comp (S.comp R)) x =
      value T x + value S (R x) := by
    simp only [value,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      inner_add_right,ContinuousLinearMap.adjoint_inner_right,map_add]
  rw [hv,ContinuousLinearMap.comp_apply]
  have hab := abs_add_le (F x - value T x - F (R x))
    (F (R x) - value S (R x) - F (L (R x)))
  rw [show F x - value T x - F (R x) + (F (R x) - value S (R x) - F (L (R x))) =
    F x - (value T x + value S (R x)) - F (L (R x)) by ring] at hab
  unfold R at *
  linarith only [hab,h1,h2]

theorem peel {F : E → ℝ} {H W : Submodule 𝕜 E} {δ : ℝ}
    (hWH : W ≤ H) (hw : finrank 𝕜 W = 3) (hd : 0 ≤ δ)
    (hb : ∃ C : ℝ, ∀ x : E, |F x| ≤ C * ‖x‖ ^ 2)
    (hf : ∀ V : Submodule 𝕜 E, V ≤ H → finrank 𝕜 V = 3 →
      ∃ T : E →L[𝕜] E, ∀ x ∈ V, |F x - RCLike.re ⟪x,T x⟫_𝕜| ≤ δ * ‖x‖ ^ 2) :
    ∃ T L : E →L[𝕜] E, ∀ x ∈ H, L x ∈ H ⊓ Wᗮ ∧ ‖L x‖ ≤ ‖x‖ ∧
      |F x - RCLike.re ⟪x,T x⟫_𝕜 - F (L x)| + δ * ‖L x‖ ^ 2 ≤ 20 * δ * ‖x‖ ^ 2 := by
  have hH := hw.ge.trans (finrank_mono hWH)
  have h1 := advance hH hd hb hf first initial
  have h2 := advance hH hd hb hf second h1
  exact advance hH hd hb hf third h2 H W le_rfl hWH hw

end
end ProjectiveMomentLifting.Axis
