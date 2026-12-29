import ProjectiveMomentLifting.CompressionAxis
import ProjectiveMomentLifting.SharpDensity

noncomputable section
namespace ProjectiveMomentLifting.Sampling
open MeasureTheory Haar OrbitLaw Grouped Transfer Positive Rates SharpDensity
open scoped InnerProductSpace Classical
variable {K E : Type} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E] [CompleteSpace E]

variable (S : Submodule K E)
local notation "G" => unitary (S →L[K] S) × unitary (Sᗮ →L[K] Sᗮ)

def turn (y : E) (v : G) : E :=
  (v.1.val (S.orthogonalProjection y) : E) + (v.2.val (Sᗮ.orthogonalProjection y) : E)

theorem turn_inner (x y : E) (v : G) :
    ⟪turn S x v,turn S y v⟫_K = ⟪x,y⟫_K := by
  unfold turn
  rw [orth_sum,unitary.inner_map_map,unitary.inner_map_map,← orth_sum,
    S.orthogonalProjection_add_orthogonalProjection_orthogonal,
    S.orthogonalProjection_add_orthogonalProjection_orthogonal]

theorem turn_project (y : E) (v : G) :
    ‖S.orthogonalProjection (turn S y v)‖^2 = ‖S.orthogonalProjection y‖^2 := by
  unfold turn
  rw [map_add, Submodule.orthogonalProjection_mem_subspace_eq_self,
    Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
      (show (v.2.val (Sᗮ.orthogonalProjection y) : E) ∈ Sᗮ from Subtype.property _),
    add_zero,unitary.norm_map]

theorem turn_unitary (v : G) : ∃ u : unitary (E →L[K] E), ∀ x, u.val x = turn S x v := by
  let A := S.subtypeL.comp (v.1.val.comp S.orthogonalProjection) +
    Sᗮ.subtypeL.comp (v.2.val.comp Sᗮ.orthogonalProjection)
  let L := A.toLinearMap.isometryOfInner (fun x y => turn_inner S x y v)
  exact ⟨unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective)), fun x => rfl⟩

variable [MeasurableSpace E] [BorelSpace E]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 2600000 in
theorem radialize (a : E) (ha : ‖a‖ = 1) {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) {c r : ℝ}
    (h : Frames K (Fin (Module.finrank K E)) f c r)
    (p : ℝ → ℝ) (hp : Continuous p) :
    ∃ H : ℝ → ℝ, (∀ t, |H t| ≤ C) ∧ (∀ (k : ℕ) (x : Fin k → E), Orthonormal K x → (∀ i, x i ∈ S) →
        (∀ y : Fin k → E, Orthonormal K y → (∀ i, y i ∈ S) →
          |(∑ i, f (x i)) - (∑ i, f (y i))| ≤ 2*r) →
        |(∑ i, f (x i)) - k*H 1| ≤ 2*r) ∧
      AEStronglyMeasurable (fun y => H (‖S.orthogonalProjection y‖^2)) (sphere K a) ∧ Frames K (Fin (Module.finrank K E))
      (fun y => H (‖S.orthogonalProjection y‖^2)) c r ∧
      (∫ y, p (‖S.orthogonalProjection y‖^2)*f y ∂sphere K a) =
      ∫ y, p (‖S.orthogonalProjection y‖^2)*H (‖S.orthogonalProjection y‖^2) ∂sphere K a := by
  letI := FiniteDimensional.proper K E
  letI : MeasurableSpace (G) := borel _
  letI : BorelSpace (G) := ⟨rfl⟩
  letI := FiniteDimensional.proper K (S →L[K] S)
  letI := FiniteDimensional.proper K (Sᗮ →L[K] Sᗮ)
  letI : SecondCountableTopology (G) := EMetric.secondCountable_of_sigmaCompact (G)
  letI : (uniform G).IsMulRightInvariant := Haar.right _
  let T := fun y => ‖S.orthogonalProjection y‖^2
  have ct : Continuous T := S.orthogonalProjection.continuous.norm.pow 2
  have hc : Continuous (Function.uncurry (turn S)) := by
    unfold Function.uncurry turn
    exact (continuous_subtype_val.comp ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd)).clm_apply
      (S.orthogonalProjection.continuous.comp continuous_fst))).add
      (continuous_subtype_val.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd)).clm_apply
      (Sᗮ.orthogonalProjection.continuous.comp continuous_fst)))
  have hm (y : E) : Measurable (fun v => f (turn S y v)) :=
    hf.comp (hc.comp (continuous_const.prodMk continuous_id)).measurable
  let F := fun y => ∫ v, f (turn S y v) ∂uniform G
  have he (y z : E) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (ht : T y = T z) : F y = F z := by
    have h₁ : ‖S.orthogonalProjection z‖ = ‖S.orthogonalProjection y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht.symm
    have h₂ : ‖Sᗮ.orthogonalProjection z‖ = ‖Sᗮ.orthogonalProjection y‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have hzy := Submodule.norm_sq_eq_add_norm_sq_projection z S
      rw [hz,h₁] at hzy
      linarith [Submodule.norm_sq_eq_add_norm_sq_projection y S,congrArg (fun t : ℝ => t^2) hy]
    let u : G := (rotation K h₁,rotation K h₂)
    have e (v : G) : turn S z (v*u) = turn S y v := by
      change (v.1.val ((rotation K h₁).val (S.orthogonalProjection z)) : E) +
        (v.2.val ((rotation K h₂).val (Sᗮ.orthogonalProjection z)) : E) = _
      rw [rotation_self,rotation_self]
      rfl
    unfold F
    conv_rhs => rw [← map_mul_right_eq_self (uniform G) u,
      integral_map (show Measurable (fun v : G => v*u) from (continuous_id.mul continuous_const).measurable).aemeasurable (hm z).aestronglyMeasurable]
    simp only [id_eq,e]
  let H := fun t => if h : ∃ y, ‖y‖ = 1 ∧ T y = t then F h.choose else 0
  have he' (y : E) (hy : ‖y‖ = 1) : H (T y) = F y := by
    have hex : ∃ z, ‖z‖ = 1 ∧ T z = T y := ⟨y,hy,rfl⟩
    unfold H
    rw [dif_pos hex]
    exact he _ _ hex.choose_spec.1 hy hex.choose_spec.2
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · intro t
    unfold H
    split
    next he =>
      simpa [Measure.real,F] using norm_integral_le_of_norm_le_const (μ := uniform G)
        (f := fun v => f (turn S he.choose v)) (C := C) (Filter.Eventually.of_forall fun v => hb _)
    next => exact (abs_zero.trans_le ((abs_nonneg _).trans (hb a)))
  · intro k x hx hs hcmp
    have hh (i) : H 1 = F (x i) := by
      have e := he' _ (hx.1 i)
      have ee : T (x i) = 1 := by
        unfold T
        rw [Submodule.orthogonalProjection_mem_subspace_eq_self (⟨x i,hs i⟩ : S)]
        change ‖x i‖^2 = 1
        rw [hx.1 i,one_pow]
      rwa [ee] at e
    have hi (i) := bounded_integral (ν := uniform G) (hm (x i)) (fun v => hb _)
    rw [abs_sub_comm,show (k:ℝ)*H 1 = ∑ i, F (x i) by simp [← hh]]
    unfold F
    rw [← integral_finset_sum _ (fun i _ => hi i)]
    apply mean_bounds (integrable_finset_sum _ fun i _ => hi i)
    intro v
    rw [abs_sub_comm]
    apply hcmp (fun i => turn S (x i) v)
    · obtain ⟨u,hu⟩ := turn_unitary S v
      simp_rw [← hu]
      exact rotate_basis hx u
    · intro i
      unfold turn
      rw [Submodule.orthogonalProjection_mem_subspace_orthogonal_precomplement_eq_zero (hs i),
        map_zero,Submodule.coe_zero,add_zero]
      exact Subtype.property _
  · have hF : Measurable F := StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
      (f := fun y v => f (turn S y v)) (hf.comp hc.measurable).stronglyMeasurable)
    exact hF.aestronglyMeasurable.congr ((Haar.support (𝕜 := K) ha).mono fun y hy => (he' y hy).symm)
  · intro b ho
    change |(∑ i, H (T (b i))) - c| ≤ r
    simp_rw [fun i => he' _ (ho.1 i)]
    have hi (i) := bounded_integral (ν := uniform G) (hm (b i)) (fun v => hb _)
    unfold F
    rw [← integral_finset_sum _ (fun i _ => hi i)]
    apply mean_bounds (integrable_finset_sum _ fun i _ => hi i)
    intro v
    obtain ⟨u,hu⟩ := turn_unitary S v
    simp_rw [← hu]
    exact h _ (rotate_basis ho u)
  · let g := fun y => if ‖y‖ = 1 then p (T y)*f y else 0
    have mg : Measurable g := Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
      ((hp.comp ct).measurable.mul hf) measurable_const
    obtain ⟨B,hB⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn
      (hp.comp ct).continuousOn
    have bg (y) : |g y| ≤ |B| * |C| := by
      unfold g
      split
      next hy =>
        rw [abs_mul]
        exact mul_le_mul ((hB y (by simp [Metric.mem_sphere,hy])).trans (le_abs_self _))
          ((hb _).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
      next => simp [mul_nonneg]
    have hi : Integrable (Function.uncurry (fun y v => g (turn S y v)))
        ((sphere K a).prod (uniform G)) :=
      bounded_integral (mg.comp hc.measurable) (fun q => bg _)
    have hh (v : G) : (∫ y, g (turn S y v) ∂sphere K a) = ∫ y, g y ∂sphere K a := by
      obtain ⟨u,hu⟩ := turn_unitary S v
      simp_rw [← hu]
      rw [← integral_map u.val.continuous.measurable.aemeasurable mg.aestronglyMeasurable,invariant]
    calc
      _ = ∫ y, g y ∂sphere K a := integral_congr_ae ((Haar.support (𝕜 := K) ha).mono fun y hy => (if_pos hy).symm)
      _ = ∫ y, ∫ v, g (turn S y v) ∂uniform G ∂sphere K a := by
        rw [integral_integral_swap hi]
        simp [hh]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Haar.support (𝕜 := K) ha] with y hy
        change _ = p (T y)*H (T y)
        rw [he' y hy]
        unfold F
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with v
        obtain ⟨u,hu⟩ := turn_unitary S v
        unfold g T
        rw [if_pos (by rw [← hu,unitary.norm_map,hy]),turn_project]

end ProjectiveMomentLifting.Sampling
