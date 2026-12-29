import ProjectiveMomentLifting.CompressionAxis

noncomputable section
namespace ProjectiveMomentLifting.Sampling
open MeasureTheory Haar OrbitLaw Grouped Transfer Positive Rates
open scoped InnerProductSpace Classical
variable {K E : Type} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E] [CompleteSpace E] {k : ℕ}

omit [CompleteSpace E] in
theorem to_basis {ι : Type} [Fintype ι] {x : ι → E} (hx : Orthonormal K x)
    (hd : Module.finrank K E = Fintype.card ι) :
    ∃ b : OrthonormalBasis ι K E, ∀ i, b i = x i := by
  have hs : Orthonormal K (Set.univ.restrict x) := hx.comp _ Subtype.val_injective
  obtain ⟨b,hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hd
  exact ⟨b,fun i => hb i (Set.mem_univ i)⟩

omit [CompleteSpace E] in
theorem total_height {x : Fin k → E} (hx : Orthonormal K x) (y : E) :
    ∑ i, height K (x i) y =
      ‖(Submodule.span K (Set.range x)).orthogonalProjection y‖^2 := by
  let S := Submodule.span K (Set.range x)
  let u : Fin k → S := fun i => ⟨x i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hu : Orthonormal K u := ⟨hx.1,fun _ _ h => hx.2 h⟩
  obtain ⟨b,hb⟩ := to_basis hu (finrank_span_eq_card hx.linearIndependent)
  have e := b.sum_sq_norm_inner (S.orthogonalProjection y)
  simp_rw [hb,Submodule.inner_orthogonalProjection_eq_of_mem_left] at e
  exact e

omit [CompleteSpace E] in
theorem mass_frames {x : Fin k → E} (hx : Orthonormal K x) :
    Frames K (Fin (Module.finrank K E)) (fun y => ∑ i, height K (x i) y) k 0 := by
  intro u hu
  obtain ⟨b,hb⟩ := to_basis hu (Fintype.card_fin _).symm
  have h (i) : (∑ j, height K (x i) (u j)) = 1 := by
    simp only [height,← hb,norm_inner_symm (x i)]
    rw [b.sum_sq_norm_inner,hx.1,one_pow]
  rw [Finset.sum_comm]
  simp [h]

variable [MeasurableSpace E] [BorelSpace E]

theorem integrable_price (p : Plan) {u x : E} (hu : ‖u‖ = 1) (_hx : ‖x‖ = 1)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    Integrable (fun y => price p.d p.a 1 (height K x y)*f y) (sphere K u) := by
  letI := FiniteDimensional.proper K E
  have hc : Continuous (fun y => price p.d p.a 1 (height K x y)) := by
    unfold price; have := height_cont (𝕜 := K) x; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hc.continuousOn
  refine (integrable_const (|B| * |C|)).mono' (hc.measurable.mul hf).aestronglyMeasurable ?_
  filter_upwards [support hu] with y hy
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ((hB y (by simp [Metric.mem_sphere,hy])).trans (le_abs_self _))
    ((hb _).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)

theorem sum_price (p : Plan) {u : E} (hu : ‖u‖ = 1)
    {x : Fin k → E} (hx : Orthonormal K x)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (∑ i, ∫ y, price p.d p.a 1 (height K (x i) y)*f y ∂sphere K u) =
      ∫ y, price p.d p.a k (‖(Submodule.span K (Set.range x)).orthogonalProjection y‖^2)*f y
        ∂sphere K u := by
  rw [← integral_finset_sum _ (fun i _ => integrable_price p hu (hx.1 i) hf hb)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Finset.sum_mul,← total_height hx]
  simp only [price,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem reproduce (p : Plan) (hd : p.d = Module.finrank K E)
    {u : E} (hu : ‖u‖ = 1) (hl : (sphere K u).map (height K u) = Beta.base p.d p.a)
    {x : Fin k → E} (hx : Orthonormal K x) {f : E → ℝ} (hp : Phase f K)
    (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    {c : ℝ} (h : Frames K (Fin (Module.finrank K E)) f c 0) :
    (∫ y, price p.d p.a k (‖(Submodule.span K (Set.range x)).orthogonalProjection y‖^2)*f y
        ∂sphere K u) = ∑ i, f (x i) := by
  rw [← sum_price p hu hx hf hb]
  have H := abs_nonpos_iff.mp ((haar_basis hu hf hb).bound h)
  rw [← hd] at H
  apply Finset.sum_congr rfl
  intro i _
  have hh := axis_price p hd hu (hx.1 i) hl hp hf hb h
  rw [H,mul_zero,sub_zero,mul_zero,abs_nonpos_iff] at hh
  exact (sub_eq_zero.mp hh).symm

theorem moments (p : Plan) (hd : p.d = Module.finrank K E)
    {u : E} (hu : ‖u‖ = 1) (hl : (sphere K u).map (height K u) = Beta.base p.d p.a)
    {x : Fin k → E} (hx : Orthonormal K x) :
    let T := fun y => ‖(Submodule.span K (Set.range x)).orthogonalProjection y‖^2
    (∫ y, price p.d p.a k (T y) ∂sphere K u) = k ∧
    (∫ y, price p.d p.a k (T y)*T y ∂sphere K u) = k := by
  let S := Submodule.span K (Set.range x)
  let T := fun y => ‖S.orthogonalProjection y‖^2
  have h1 : Frames K (Fin (Module.finrank K E)) (fun _ : E => 1) (Module.finrank K E) 0 := by
    intro b _
    simp
  constructor
  · simpa using reproduce p hd hu hl hx (fun _ _ _ => rfl) measurable_const
      (C := 1) (fun _ => by simp) h1
  let F := fun y => min (T y) 1
  have hu' (y : E) (hy : ‖y‖ = 1) : F y = T y := by
    apply min_eq_left
    unfold T
    nlinarith [Submodule.norm_sq_eq_add_norm_sq_projection y S,sq_nonneg ‖Sᗮ.orthogonalProjection y‖]
  have hf : Measurable F := (S.orthogonalProjection.continuous.norm.pow 2).measurable.min measurable_const
  have hb (y) : |F y| ≤ 1 := by
    unfold F T
    rw [abs_of_nonneg (by positivity)]
    exact min_le_right _ _
  have hp : Phase F K := by
    intro z hz y
    simp [F,T,map_smul,norm_smul,hz]
  have he : Frames K (Fin (Module.finrank K E)) F k 0 := by
    intro b ho
    simp_rw [fun i => hu' _ (ho.1 i)]
    have H := mass_frames hx b ho
    simp_rw [total_height hx] at H
    exact H
  have hh := reproduce p hd hu hl hx hp hf hb he
  have hval (i : Fin k) : F (x i) = 1 := by
    rw [hu' _ (hx.1 i)]
    change ‖(Submodule.span K (Set.range x)).orthogonalProjection (x i)‖^2 = 1
    rw [← total_height hx]
    simp [height,orthonormal_iff_ite.mp hx,apply_ite norm]
  simp only [hval,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  refine Eq.trans (integral_congr_ae ?_) hh
  filter_upwards [support hu] with y hy
  rw [hu' _ hy]

end ProjectiveMomentLifting.Sampling
