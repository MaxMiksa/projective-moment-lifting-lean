import ProjectiveMomentLifting.Projectors
import ProjectiveMomentLifting.Ratio

/-! Every signed spherical direction is tested by a finite frame. -/
noncomputable section
namespace ProjectiveMomentLifting.Anchor
open MeasureTheory Realized Measured Coordinates Grouped Borel
open scoped Haar ComplexConjugate BoundedContinuousFunction
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "U" => Coordinates.Unit E
local notation "A" => unitary (E →L[𝕜] E)
local notation "Z" => (Fin p.d → E)
local notation "ip" => @inner 𝕜 E _

variable [MeasurableSpace E] [BorelSpace E]

theorem all_columns (c : OrthonormalBasis (Fin p.d) 𝕜 E) :
    ∃ u : A, ∀ i, vec (col b i u) = c i := by
  let l := b.repr.trans c.repr.symm
  refine ⟨unitary.linearIsometryEquiv.symm l,fun i => ?_⟩
  change l (b i) = c i
  apply c.repr.injective
  simp [l]

theorem discrete {C : ℝ} (ht : Ratio.Target 𝕜 E p.d C) (hc : 0 ≤ C)
    (a : Iso p.d (feature b)) (f : Z →ᵇ ℝ) :
    |(p.d:ℝ) * ∫ z, f z ∂law b a| ≤ C * ‖Prices.columnSum (frame b) (frame_cont b) f‖ := by
  letI := FiniteDimensional.proper 𝕜 E
  let g := f ∘ normalized b
  have hm : @Measurable _ ℝ (borel E) _ g := by
    rw [← BorelSpace.measurable_eq]
    exact f.continuous.measurable.comp (normalized_meas b)
  have hs (x : E) (z : 𝕜) (hz : z ≠ 0) : g (z • x) = g x := by
    simp only [g,Function.comp_apply,normalized_smul b x z hz]
  have hb (x : E) : |g x| ≤ ‖f‖ :=
    (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _)
  have hu (c : OrthonormalBasis (Fin p.d) 𝕜 E) :
      |∑ i, g (c i)| ≤ ‖Prices.columnSum (frame b) (frame_cont b) f‖ := by
    obtain ⟨u,he⟩ := all_columns b c
    simp_rw [← he,g,Function.comp_apply,normalized_unit]
    exact (Real.norm_eq_abs _).symm.trans_le
      ((Prices.columnSum (frame b) (frame_cont b) f).norm_coe_le_norm u)
  obtain ⟨n,v,hv,he⟩ := Families.finite_frame b a (f.continuous.comp (proj_cont b))
  have h := Ratio.signed ht hc (hd p) g hm hs hb hu b v hv
  have e (i) : ‖v i‖^2 * g (v i) = ‖v i‖^2 * (f ∘ proj b) (Families.ray b (v i)) := by
    by_cases hi : v i = 0
    · simp [hi]
    simp [g,normalized_ray b _ hi]
  rw [law_eval b a f.continuous.measurable]
  simp_rw [e] at h
  rw [he] at h
  exact h

theorem budget_of_target {C : ℝ} (ht : Ratio.Target 𝕜 E p.d C) (hc : 0 ≤ C)
    (u : A) (a : Iso p.d (feature b)) : budget b u a ((C+1)/p.d) := by
  letI := FiniteDimensional.proper 𝕜 E
  have hd' : 0 < (p.d:ℝ) := by exact_mod_cast hd p
  apply Prices.existence _ _ _ (frame_cont b) (by positivity)
  intro f
  let R := ‖Prices.columnSum (frame b) (frame_cont b) f‖
  have h := discrete b ht hc a f
  have k : |(p.d:ℝ) * ∫ z, f z ∂law b (base (columns b) u)| ≤ R := by
    rw [base_eval b u f.continuous.measurable]
    exact (Real.norm_eq_abs _).symm.trans_le
      ((Prices.columnSum (frame b) (frame_cont b) f).norm_coe_le_norm u)
  change |(∫ z, f z ∂law b a) - ∫ z, f z ∂law b (base (columns b) u)| ≤ _ * R
  rw [div_mul_eq_mul_div,le_div_iff₀ hd',mul_comm]
  rw [← abs_of_pos hd',← abs_mul,mul_sub]
  exact (abs_sub _ _).trans ((add_le_add h k).trans_eq (by unfold R;ring))

theorem optimal {C : ℝ} (u : A) (h : ∀ a, budget b u a C) :
    (∀ a, budget b u a (price b u a)) ∧ cIso b u ≤ C ∧
      ∀ a, budget b u a (cIso b u) := by
  letI := FiniteDimensional.proper 𝕜 E
  letI : Nonempty (Iso p.d (feature b)) := ⟨base (columns b) u⟩
  have h₁ (a) : budget b u a (price b u a) :=
    Prices.attained _ _ _ (frame_cont b) (h a)
  have h₂ (a) : price b u a ≤ C := Prices.cost_le _ _ _ (h a)
  refine ⟨h₁,ciSup_le h₂,fun a => ?_⟩
  obtain ⟨μ,ν,hμ,hν,he,hl⟩ := h₁ a
  have hb : BddAbove (Set.range (price b u)) := ⟨C,by rintro _ ⟨z,rfl⟩; exact h₂ z⟩
  exact ⟨μ,ν,hμ,hν,he.trans (le_ciSup hb a),hl⟩

end ProjectiveMomentLifting.Anchor
