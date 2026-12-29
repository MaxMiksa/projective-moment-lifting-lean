import ProjectiveMomentLifting.Haar
import ProjectiveMomentLifting.Sphere
import ProjectiveMomentLifting.Finite
import ProjectiveMomentLifting.Dirichlet

noncomputable section
namespace ProjectiveMomentLifting.OrbitLaw
open MeasureTheory Haar Transfer Grouped
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]
local notation "G" => unitary (E →L[𝕜] E)
local notation "N" => Fin (Module.finrank 𝕜 E)
local notation "D" => (Module.finrank 𝕜 E : ℝ)
local notation "ip" => @inner 𝕜 E _
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

section Borel
variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem bounded_integral {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) : Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hb y)

omit [CompleteSpace E] in
theorem basis_push {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (u : Ω → N → E) (hm : ∀ i, Measurable fun a => u a i)
    (ho : ∀ a, Orthonormal 𝕜 (u a)) :
    basisMean 𝕜 f (∑ i, ∫ a, f (u a i) ∂ν) := by
  haveI := FiniteDimensional.proper 𝕜 E
  have hu' := measurable_pi_lambda u hm
  have hm' (i : N) : Measurable (fun v : N → E => v i) := measurable_pi_apply i
  rw [BorelSpace.measurable_eq (α := N → E)] at hu' hm'
  letI := borel (N → E)
  letI : BorelSpace (N → E) := ⟨rfl⟩
  have hu : Measurable u := hu'
  have hs : Measurable (fun v : N → E => ∑ i, f (v i)) :=
    Finset.measurable_sum _ fun i _ => hf.comp (hm' i)
  have hi (i : N) (_ : i ∈ Finset.univ) : Integrable (fun a => f (u a i)) ν :=
    bounded_integral (hf.comp (hm i)) (fun a => hb _)
  refine ⟨ν.map u,isProbabilityMeasure_map hu.aemeasurable,?_,?_,?_⟩
  · have hclosed : IsClosed {v : N → E | Orthonormal 𝕜 v} := by
      simp only [orthonormal_iff_ite]
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
    exact (ae_map_iff hu.aemeasurable hclosed.measurableSet).mpr (Filter.Eventually.of_forall ho)
  · exact (integrable_map_measure hs.aestronglyMeasurable hu.aemeasurable).mpr
      (integrable_finset_sum _ hi)
  · rw [integral_map hu.aemeasurable hs.aestronglyMeasurable,integral_finset_sum _ hi]

omit [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] in
theorem rotate_basis {ι : Type*} {v : ι → E} (hv : Orthonormal 𝕜 v) (u : G) :
    Orthonormal 𝕜 (fun i => u.val (v i)) :=
  ⟨fun i => (unitary.norm_map u _).trans (hv.1 i),
    fun _ _ hij => (unitary.inner_map_map u _ _).trans (hv.2 hij)⟩

theorem haar_basis {a : E} (ha : ‖a‖ = 1) {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    basisMean 𝕜 f (D * ∫ y, f y ∂sphere 𝕜 a) := by
  let b := stdOrthonormalBasis 𝕜 E
  have h := basis_push (ν := uniform G) hf hb
    (fun u i => u.val (b i)) (fun i => (eval_cont _).measurable)
    (fun u => rotate_basis b.orthonormal u)
  have he (i : N) :
      (∫ u : G, f (u.val (b i)) ∂uniform G) = ∫ y, f y ∂sphere 𝕜 a := by
    rw [← independent (𝕜 := 𝕜) (ha.trans (b.norm_eq_one i).symm),sphere,
      integral_map (eval_cont _).measurable.aemeasurable hf.aestronglyMeasurable]
  simpa [he] using h

theorem mixed_basis {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (v : Ω → N → E) (hm : ∀ i, Measurable fun a => v a i)
    (hv : ∀ a, Orthonormal 𝕜 (v a)) :
    basisMean 𝕜 f (∑ i, ∫ a, profile 𝕜 x w f (height 𝕜 x (v a i)) ∂ν) := by
  haveI := FiniteDimensional.proper 𝕜 E
  let u := fun (p : Ω × fixer 𝕜 x) i => p.2.val.val (v p.1 i)
  have hu (i : N) : Measurable (fun p => u p i) :=
    (action_cont x).measurable.comp (((hm i).comp measurable_fst).prodMk measurable_snd)
  have h := basis_push (ν := ν.prod (uniform (fixer 𝕜 x))) hf hb u hu
    (fun p => rotate_basis (hv p.1) p.2.val)
  have he (i : N) : (∫ p, f (u p i) ∂ν.prod (uniform (fixer 𝕜 x))) =
      ∫ a, profile 𝕜 x w f (height 𝕜 x (v a i)) ∂ν := by
    rw [integral_prod _ (bounded_integral (f := fun p => f (u p i)) (hf.comp (hu i)) (fun p => hb _))]
    apply integral_congr_ae
    filter_upwards with a
    exact (profile_eq hx hw ho hp ((hv a).1 i)).symm
  simp_rw [he] at h
  exact h

theorem axis_basis {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (i : N) : basisMean 𝕜 f (f x + (D-1)*profile 𝕜 x w f 0) := by
  obtain ⟨b,hi⟩ := Positive.basis_through (𝕜 := 𝕜) (by simp) i hx
  have h := basis_push (ν := uniform (fixer 𝕜 x)) hf hb
    (fun u j => u.val.val (b j)) (fun j => ((eval_cont _).comp continuous_subtype_val).measurable)
    (fun u => rotate_basis b.orthonormal u.val)
  change basisMean 𝕜 f (∑ j, average 𝕜 x f (b j)) at h
  let c := profile 𝕜 x w f 0
  have he (j : N) : average 𝕜 x f (b j) = (if j = i then f x - c else 0) + c := by
    by_cases hij : j = i
    · rw [hij,hi,average_fixed,if_pos rfl,sub_add_cancel]
    · have hz : height 𝕜 x (b j) = 0 := by
        rw [height,← hi,b.orthonormal.2 (Ne.symm hij),norm_zero]; norm_num
      rw [← profile_eq hx hw ho hp (b.norm_eq_one j),hz,if_neg hij,zero_add]
  simp_rw [he,Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  convert h using 1
  unfold c
  ring

omit [CompleteSpace E] in
theorem prescribed {x : E} (hx : ‖x‖ = 1) (p : Ω → N → ℝ)
    (hm : ∀ i, Measurable fun a => p a i) (hn : ∀ a i, 0 ≤ p a i)
    (hs : ∀ a, ∑ i, p a i = 1) :
    ∃ v : Ω → N → E, (∀ i, Measurable fun a => v a i) ∧
      (∀ a, Orthonormal 𝕜 (v a)) ∧ ∀ a i, height 𝕜 x (v a i) = p a i := by
  letI := FiniteDimensional.complete 𝕜 E
  letI := FiniteDimensional.proper 𝕜 E
  letI := borel 𝕜
  letI : BorelSpace 𝕜 := ⟨rfl⟩
  let b := stdOrthonormalBasis 𝕜 E
  let r := fun a i => (Real.sqrt (p a i) : 𝕜)
  let y := fun a => ∑ i, r a i • b i
  have hy (a) (i : N) : ip (b i) (y a) = r a i :=
    b.orthonormal.inner_right_sum (r a) (Finset.mem_univ i)
  have hsq (a) (i : N) : ‖r a i‖ ^ 2 = p a i := by
    simp [r,Real.sq_sqrt (hn a i)]
  have he (a) : ‖y a‖ = ‖x‖ := by
    have hh := b.sum_sq_norm_inner (y a)
    simp_rw [hy,hsq,hs] at hh
    rw [hx]
    nlinarith [norm_nonneg (y a)]
  let u := fun a => rotation 𝕜 (he a)
  refine ⟨fun a i => (u a).val (b i),?_,fun a => rotate_basis b.orthonormal (u a),?_⟩
  · intro i
    have my : Measurable y := Finset.measurable_sum _ fun j _ =>
      (RCLike.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
        (hm j))).smul measurable_const
    have mi {l k : Ω → E} (hl : Measurable l) (hk : Measurable k) :
        Measurable fun a => ip (l a) (k a) :=
      (continuous_fst.inner continuous_snd).measurable.comp (hl.prodMk hk)
    simp only [u,rotation_apply]
    exact measurable_const.sub (((mi (my.sub measurable_const) measurable_const).div
      (mi (my.sub measurable_const) my)).smul (my.sub measurable_const))
  · intro a i
    have hux : (u a).val (y a) = x := rotation_self (he a)
    rw [height,← hux,unitary.inner_map_map,norm_inner_symm,hy,hsq]

theorem basis_marginals {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (p : Ω → N → ℝ) (hm : ∀ i, Measurable fun a => p a i)
    (hn : ∀ a i, 0 ≤ p a i) (hs : ∀ a, ∑ i, p a i = 1) :
    basisMean 𝕜 f (∑ i, ∫ a, profile 𝕜 x w f (p a i) ∂ν) := by
  obtain ⟨v,mv,hv,he⟩ := prescribed hx p hm hn hs
  have h := mixed_basis (ν := ν) hx hw ho hp hf hb v mv hv
  simp_rw [he] at h
  exact h

omit [CompleteSpace E] in
theorem ray_section {a : E} (ha : ‖a‖ = 1) :
    ∃ r : E → E, Measurable r ∧ (∀ y, ‖r y‖ = 1) ∧
      (∀ y, ‖y‖ = 1 → ∃ c : 𝕜, ‖c‖ = 1 ∧ r y = c • y) ∧
      ∀ (z : 𝕜), ‖z‖ = 1 → ∀ y, r (z • y) = r y := by
  classical
  letI := FiniteDimensional.proper 𝕜 E
  letI := borel 𝕜
  letI : BorelSpace 𝕜 := ⟨rfl⟩
  let b := stdOrthonormalBasis 𝕜 E
  have aux (s : Finset N) :
      ∃ c : E → 𝕜, Measurable c ∧ (∀ y, ‖c y‖ = 1) ∧
        ∀ (z : 𝕜), ‖z‖ = 1 → ∀ y, (∃ i ∈ s, ip (b i) y ≠ 0) → c (z • y) * z = c y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,measurable_const,fun _ => norm_one,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨c,hc,hc',he⟩ := ih
      let d := fun y => ip (b i) y
      have md : Measurable d := (continuous_const.inner continuous_id).measurable
      refine ⟨fun y => if d y = 0 then c y else (‖d y‖ : 𝕜) / d y,
        Measurable.ite (measurableSet_eq_fun md measurable_const) hc
          ((RCLike.continuous_ofReal.measurable.comp md.norm).div md),?_,?_⟩
      · intro y
        dsimp only
        split
        · exact hc' y
        next hy => simp [norm_div,div_self (norm_ne_zero_iff.mpr hy)]
      · intro z hz y hy
        have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
        have hd : d (z • y) = z * d y := inner_smul_right _ _ _
        dsimp only
        rw [hd]
        by_cases h : d y = 0
        · rw [if_pos h,if_pos (mul_eq_zero_of_right z h)]
          apply he z hz
          obtain ⟨j,hj,hj'⟩ := hy
          exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hj' h),hj'⟩
        · rw [if_neg (mul_ne_zero hz' h),if_neg h,norm_mul,hz,one_mul]
          field_simp; ring
  obtain ⟨c,hc,hn,he⟩ := aux Finset.univ
  refine ⟨fun y => if ‖y‖ = 1 then c y • y else a,
    Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
      (hc.smul measurable_id) measurable_const,?_,?_,?_⟩
  · intro y
    dsimp only
    split
    next h => rw [norm_smul,hn,one_mul,h]
    next => exact ha
  · intro y hy
    exact ⟨c y,hn y,if_pos hy⟩
  · intro z hz y
    dsimp only
    rw [norm_smul,hz,one_mul]
    split
    next h =>
      have hne : ∃ i ∈ Finset.univ, ip (b i) y ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        have hz' (i : N) : ip (b i) y = 0 :=
          not_not.mp (fun hh => hno ⟨i,Finset.mem_univ i,hh⟩)
        have hsum := b.sum_sq_norm_inner y
        simp [hz',h] at hsum
      rw [smul_smul,he z hz y hne]
    next => rfl

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem perpendicular (hd : 2 ≤ Module.finrank 𝕜 E) {x : E} (hx : ‖x‖ = 1) :
    ∃ w : E, ‖w‖ = 1 ∧ ip x w = 0 := by
  let i : N := ⟨0,by omega⟩
  let j : N := ⟨1,by omega⟩
  obtain ⟨b,hb⟩ := Positive.basis_through (𝕜 := 𝕜) (by simp) i hx
  exact ⟨b j,b.norm_eq_one _,hb ▸ b.orthonormal.2 (show i ≠ j by
    intro h; have := congrArg Fin.val h; simp [i,j] at this)⟩

theorem one_axis {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    (sphere 𝕜 a).map (height 𝕜 x) = (sphere 𝕜 a).map (height 𝕜 a) := by
  let u := rotation 𝕜 (ha.trans hx.symm)
  have he : height 𝕜 x ∘ u.val = height 𝕜 a := by
    funext y
    change ‖ip x (u.val y)‖^2 = _
    rw [← show u.val a = x from rotation_self _,unitary.inner_map_map]
    rfl
  calc
    _ = ((sphere 𝕜 a).map u.val).map (height 𝕜 x) := by rw [invariant]
    _ = _ := by rw [Measure.map_map (height_cont x).measurable u.val.continuous.measurable,he]

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] in
theorem section_integrand {r : E → E} (hr : Measurable r) (hu : ∀ y, ‖r y‖ = 1)
    {g : E → ℝ} (hg : Sphere.OnSphere g) : Measurable (g ∘ r) := by
  let S : Set E := {y : E | ‖y‖ = 1}
  have hm : Measurable (fun y : S => g y) := by
    rw [BorelSpace.measurable_eq (α := S)]
    exact hg
  exact hm.comp (Measurable.subtype_mk (p := fun y => y ∈ S) (f := r) (h := hu) hr)

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] in
theorem section_height {r : E → E}
    (hr : ∀ y, ‖y‖ = 1 → ∃ c : 𝕜, ‖c‖ = 1 ∧ r y = c • y)
    (x : E) {y : E} (hy : ‖y‖ = 1) : height 𝕜 x (r y) = height 𝕜 x y := by
  obtain ⟨c,hc,he⟩ := hr y hy
  rw [height,he,inner_smul_right,norm_mul,hc,one_mul]
  rfl

theorem padded_marginals {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    {j z : ℕ} (hd : j + z = Module.finrank 𝕜 E)
    (p : Ω → Fin j → ℝ) (hm : Measurable p)
    (hs : ∀ᵐ a ∂ν, (∀ i, 0 < p a i) ∧ ∑ i, p a i = 1) :
    basisMean 𝕜 f ((z:ℝ) * profile 𝕜 x w f 0 +
      ∑ i, ∫ a, profile 𝕜 x w f (p a i) ∂ν) := by
  classical
  let e : (Fin j ⊕ Fin z) ≃ N := finSumFinEquiv.trans (finCongr hd)
  let S : Set Ω := {a | (∀ i, 0 < p a i) ∧ ∑ i, p a i = 1}
  have ms : MeasurableSet S := by
    unfold S
    rw [Set.setOf_and,Set.setOf_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp hm)).inter
      ((Dirichlet.measurable_total.comp hm) (measurableSet_singleton 1))
  obtain ⟨a₀,ha⟩ := hs.exists
  let q := fun a => if a ∈ S then p a else p a₀
  have mq : Measurable q := Measurable.ite ms hm measurable_const
  have hq (a) : (∀ i, 0 < q a i) ∧ ∑ i, q a i = 1 := by
    unfold q
    split
    next h => exact h
    next => exact ha
  let r := fun a i => Sum.elim (q a) (fun _ => (0:ℝ)) (e.symm i)
  have mr (i) : Measurable (fun a => r a i) := by
    unfold r
    cases e.symm i with
    | inl k => exact (measurable_pi_apply k).comp mq
    | inr k => exact measurable_const
  have nr (a i) : 0 ≤ r a i := by
    unfold r
    cases e.symm i with
    | inl k => exact ((hq a).1 k).le
    | inr k => exact le_rfl
  have sr (a) : ∑ i, r a i = 1 := by
    rw [← Equiv.sum_comp e (r a), Fintype.sum_sum_type]
    simp [r,(hq a).2]
  have h := basis_marginals (ν := ν) hx hw ho hp hf hb r mr nr sr
  rw [← Equiv.sum_comp e (fun i => ∫ a, profile 𝕜 x w f (r a i) ∂ν),
    Fintype.sum_sum_type] at h
  have eq (i) : (∫ a, profile 𝕜 x w f (q a i) ∂ν) =
      ∫ a, profile 𝕜 x w f (p a i) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hs] with a ha'
    rw [show q a = p a from if_pos (show a ∈ S from ha')]
  simpa [r,eq,add_comm] using h

theorem dirichlet_basis {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    {j z : ℕ} (hd : j + z = Module.finrank 𝕜 E) (hj : 2 ≤ j)
    (s : Fin j → ℝ) (hs : ∀ i, 0 < s i) :
    basisMean 𝕜 f ((z:ℝ) * profile 𝕜 x w f 0 +
      ∑ i, ∫ t, profile 𝕜 x w f t ∂Beta.law (s i) (Dirichlet.total s - s i)) := by
  obtain ⟨m,rfl⟩ : ∃ m, j = m+2 := ⟨j-2,by omega⟩
  haveI := Dirichlet.probability hs
  have h := padded_marginals hx hw ho hp hf hb hd id measurable_id (Dirichlet.support hs)
  have he (i : Fin (m+2)) :
      (∫ t, profile 𝕜 x w f t ∂Beta.law (s i) (Dirichlet.total s - s i)) =
      ∫ a, profile 𝕜 x w f (a i) ∂Dirichlet.law s := by
    rw [← Dirichlet.marginal hs i, integral_map (measurable_pi_apply i).aemeasurable
      (profile_measurable x w hf).aestronglyMeasurable]
  simp_rw [he]
  exact h

set_option maxHeartbeats 800000 in
theorem grouped_basis {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (p : Plan) (hd : p.d = Module.finrank 𝕜 E) (hr : p.r = 0) :
    basisMean 𝕜 f ((p.z:ℝ) * profile 𝕜 x w f 0 +
      p.j * ∫ t, profile 𝕜 x w f t ∂Beta.law (p.a+1) ((D-1)*p.a)) := by
  have hj : 2 ≤ p.j := by
    unfold Plan.j
    rcases p.valid with ⟨hn,h⟩ | ⟨hn,h⟩ <;> rw [hn] <;> omega
  have ha : 0 < p.a + 1 := by unfold Plan.a; positivity
  have hsum : p.j + p.z = Module.finrank 𝕜 E := by have := p.slots.1; omega
  have h := dirichlet_basis hx hw ho hp hf hb hsum hj (fun _ => p.a + 1) (fun _ => ha)
  have he : (p.j:ℝ)*(p.a+1)-(p.a+1) = (D-1)*p.a := by
    rw [← hd]
    have hq : (p.n + 1) * p.j = p.d + p.n := by
      have hq := Nat.mod_add_div (p.d+p.n) (p.n+1)
      change p.r + (p.n+1) * p.j = _ at hq
      simpa [hr] using hq
    have hq' : ((p.n:ℝ)+1) * p.j = p.d + (p.n:ℝ) := by exact_mod_cast hq
    have hn : (p.n:ℝ) ≠ 0 := by exact_mod_cast (show p.n ≠ 0 by have := p.valid; omega)
    unfold Plan.a
    field_simp
    linarith
  simp only [Dirichlet.total, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,he] at h
  exact h
end Borel

variable (𝕜 E) in
def AxisLaw (n : ℕ) : Prop :=
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  ∃ a : E, ‖a‖ = 1 ∧ (sphere 𝕜 a).map (height 𝕜 a) = Beta.base D (1/n)

set_option maxHeartbeats 800000 in
theorem geometry {n : ℕ} (hd : 2 ≤ Module.finrank 𝕜 E) (h : AxisLaw 𝕜 E n) :
    Nonempty (Sphere.Geometry 𝕜 E n) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := FiniteDimensional.proper 𝕜 E
  obtain ⟨a,ha,hl⟩ := h
  obtain ⟨r,hr,hu,hs,hp⟩ := ray_section (𝕜 := 𝕜) ha
  let μ := sphere 𝕜 a
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = 1 := support ha
  have hlat (x : E) (hx : ‖x‖ = 1) :
      μ.map (height 𝕜 x) = Beta.base D (1/n) := (one_axis ha hx).trans hl
  have hid : ∀ᵐ y ∂μ.map r, r y = y := by
    apply (ae_map_iff hr.aemeasurable (show MeasurableSet {y | r y = y} from measurableSet_eq_fun hr measurable_id)).mpr
    filter_upwards [hμ] with y hy
    obtain ⟨z,hz,he⟩ := hs y hy
    exact (congrArg r he).trans (hp z hz y)
  refine ⟨⟨r,fun y hy => ⟨hu y,?_⟩,?_,μ.map r,isProbabilityMeasure_map hr.aemeasurable,
    hid.mono (fun y hy => hy ▸ hu y),?_,?_⟩⟩
  · obtain ⟨c,_,hc⟩ := hs y hy
    exact ⟨c,hc⟩
  · intro x y hx hy he
    obtain ⟨c,hc,hc'⟩ := hs x hx
    obtain ⟨d,_,hd'⟩ := hs y hy
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    exact ⟨c⁻¹*d,by rw [mul_smul,← hd',he,hc',inv_smul_smul₀ hc0]⟩
  · intro x hx
    change (μ.map r).map (height 𝕜 x) = _
    rw [Measure.map_map (height_cont x).measurable hr,← hlat x hx]
    exact Measure.map_congr (hμ.mono fun _ hy => section_height hs x hy)
  · intro p hpd hpn hpr x hx g hg hb
    obtain ⟨C,hC⟩ := hb
    obtain ⟨w,hw,ho⟩ := perpendicular hd hx
    have hm := section_integrand hr hu hg
    have hb' (y) : |(g ∘ r) y| ≤ C := hC _ (hu y)
    have hp' : Phase (g ∘ r) 𝕜 := fun z hz y => congrArg g (hp z hz y)
    have hmg : AEStronglyMeasurable g (μ.map r) :=
      hm.aestronglyMeasurable.congr (hid.mono fun y hy => congrArg g hy)
    refine ⟨profile 𝕜 x w (g ∘ r),?_,axis_basis hx hw ho hp' hm hb' ⟨0,by omega⟩,?_,
      grouped_basis hx hw ho hp' hm hb' p hpd hpr⟩
    · have he := disintegrate hx hw ho ha hp' hm hb' (b := fun t => t) measurable_id
        (B := 1) (fun t ht => by rw [abs_of_nonneg ht.1]; exact ht.2)
      rw [show p.a = 1/(n:ℝ) by rw [Plan.a,hpn],← hlat x hx,he]
      change _ = ∫ y, height 𝕜 x y * g y ∂μ.map r
      have hmul : AEStronglyMeasurable (fun y => height 𝕜 x y * g y) (μ.map r) :=
        (height_cont (𝕜 := 𝕜) x).measurable.aestronglyMeasurable.mul hmg
      rw [integral_map hr.aemeasurable hmul]
      apply integral_congr_ae
      filter_upwards [hμ] with y hy
      rw [section_height hs x hy]
      rfl
    · rw [integral_map hr.aemeasurable hmg]
      exact haar_basis ha hm hb'

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] in
theorem geometries {n : ℕ}
    (h : ∀ V : Submodule 𝕜 E, ∀ [FiniteDimensional 𝕜 V] [CompleteSpace V],
      7 ≤ Module.finrank 𝕜 V → Module.finrank 𝕜 V % 6 = 1 → AxisLaw 𝕜 V n) :
    Sphere.Geometries 𝕜 E n := by
  intro V hV hd hm
  letI := FiniteDimensional.complete 𝕜 V
  exact geometry (by omega) (h V hd hm)

section Coordinates
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [CompleteSpace F]

theorem axis_transport {n : ℕ} (e : E ≃ₗᵢ[𝕜] F) (h : AxisLaw 𝕜 E n) :
    AxisLaw 𝕜 F n := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := borel F
  letI : BorelSpace F := ⟨rfl⟩
  obtain ⟨a,ha,hl⟩ := h
  have hea : ‖e a‖ = 1 := (e.norm_map a).trans ha
  have hm := e.continuous.measurable
  haveI := isProbabilityMeasure_map (μ := sphere 𝕜 a) hm.aemeasurable
  have he : (sphere 𝕜 a).map e = sphere 𝕜 (e a) := by
    apply unique_sphere hea
    · rw [ae_map_iff hm.aemeasurable (isClosed_eq continuous_norm continuous_const).measurableSet]
      exact (support (𝕜 := 𝕜) ha).mono fun y hy => (e.norm_map y).trans hy
    · intro u
      let v := (e.trans (unitary.linearIsometryEquiv u)).trans e.symm
      let g := unitary.linearIsometryEquiv.symm v
      have he' : u.val ∘ e = e ∘ g.val := by
        funext y
        exact (e.apply_symm_apply (u.val (e y))).symm
      rw [Measure.map_map u.val.continuous.measurable hm,he',
        ← Measure.map_map hm g.val.continuous.measurable,invariant]
  refine ⟨e a,hea,?_⟩
  have he' : height 𝕜 (e a) ∘ e = height 𝕜 a := by
    funext y
    simp [height,e.inner_map_map]
  rw [← he,Measure.map_map (height_cont _).measurable hm,he',← e.toLinearEquiv.finrank_eq]
  exact hl

variable (𝕜) in
def CoordinateLaw (d n : ℕ) : Prop :=
  AxisLaw 𝕜 (EuclideanSpace 𝕜 (Fin d)) n

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] in
theorem geometries_of_coordinates {n : ℕ}
    (h : ∀ d : ℕ, 7 ≤ d → d % 6 = 1 → CoordinateLaw 𝕜 d n) :
    Sphere.Geometries 𝕜 E n := by
  apply geometries
  intro V _ _ hd hm
  exact axis_transport (stdOrthonormalBasis 𝕜 V).repr.symm (h _ hd hm)
end Coordinates

section Radial
variable {d n : ℕ}
local notation "V" => EuclideanSpace 𝕜 (Fin d)

theorem coordinates_of_invariant [MeasurableSpace V] [BorelSpace V]
    (i : Fin d) (m : Measure V) [IsProbabilityMeasure m]
    (hz : ∀ᵐ y ∂m, y ≠ 0)
    (hi : ∀ e : V ≃ₗᵢ[𝕜] V, m.map e = m)
    (hl : m.map (fun y => ‖y i‖^2 / ‖y‖^2) = Beta.base d (1/(n:ℝ))) :
    CoordinateLaw 𝕜 d n := by
  let a : V := EuclideanSpace.single i 1
  have ha : ‖a‖ = 1 := by simp [a]
  have h : (sphere 𝕜 a).map (height 𝕜 a) = Beta.base d (1/(n:ℝ)) := by
    rw [← direction_law ha hz hi,Measure.map_map (height_cont _).measurable direction_measurable]
    refine Eq.trans (Measure.map_congr ?_) hl
    filter_upwards with y
    simp [Function.comp,height,direction,inner_smul_right,a,EuclideanSpace.inner_single_left,
      norm_mul,mul_pow,div_eq_mul_inv,mul_comm]
  have aux : ∀ [mV : MeasurableSpace V] [BorelSpace V],
      (sphere 𝕜 a).map (height 𝕜 a) = Beta.base d (1/(n:ℝ)) → CoordinateLaw 𝕜 d n := by
    intro mV hV h'
    have he : mV = borel V := hV.measurable_eq
    subst mV
    exact ⟨a,ha,by rw [finrank_euclideanSpace_fin]; exact h'⟩
  exact aux h

theorem coordinates_of_radial [MeasurableSpace V] [BorelSpace V]
    (i : Fin d) (m : Measure V) [IsProbabilityMeasure m]
    (vol : Measure V) [vol.IsAddHaarMeasure] [NoAtoms vol]
    {ρ : ℝ → ENNReal} (hρ : Measurable ρ)
    (hm : m = vol.withDensity (fun y => ρ ‖y‖))
    (hl : m.map (fun y => ‖y i‖^2 / ‖y‖^2) = Beta.base d (1/(n:ℝ))) :
    CoordinateLaw 𝕜 d n := by
  refine coordinates_of_invariant i m ?_ ?_ hl
  · rw [hm]
    have hne : ∀ᵐ y ∂vol, y ≠ 0 := by simp [ae_iff]
    exact (withDensity_absolutelyContinuous _ _).ae_le hne
  · intro e
    rw [hm,radial_invariant vol hρ e]
end Radial


section MatrixModel
open ProjectiveMomentLifting.Quotient
variable {d : ℕ} (b : OrthonormalBasis (Fin d) 𝕜 E)

def coords (x : E) : Vec 𝕜 d := fun i => ip (b i) x

def realize (x : Vec 𝕜 d) : E := ∑ i, x i • b i

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem coords_realize (x : Vec 𝕜 d) : coords b (realize b x) = x :=
  funext fun i => b.orthonormal.inner_right_sum x (Finset.mem_univ i)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem realize_unit {x : Vec 𝕜 d} (hx : UnitVec x) : ‖realize b x‖ = 1 := by
  have h := b.sum_sq_norm_inner (realize b x)
  change ∑ i, ‖coords b (realize b x) i‖^2 = _ at h
  rw [coords_realize,hx] at h
  nlinarith [norm_nonneg (realize b x)]

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem matrix_representation (T : E →L[𝕜] E) (hT : T.toLinearMap.IsSymmetric) :
    ∃ A : Square 𝕜 d, Hermitian A ∧ ∀ x, Q A x = Positive.quad T (realize b x) := by
  refine ⟨fun i j => ip (b i) (T (b j)),?_,?_⟩
  · intro i j
    rw [inner_conj_symm]
    exact (hT _ _).symm
  · intro x
    rw [Positive.quad_right,Q,realize,sum_inner]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left,map_sum, inner_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,inner_smul_right,mul_comm]

omit [CompleteSpace E] in
theorem coord_basis (hd : Module.finrank 𝕜 E = d)
    {u : Fin d → E} (hu : Orthonormal 𝕜 u) :
    Quotient.Basis (fun i => coords b (u i)) := by
  have hs : Orthonormal 𝕜 (Set.univ.restrict u) :=
    hu.comp _ Subtype.val_injective
  obtain ⟨v,hv⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simpa using hd)
  have he : u = ⇑v := funext fun i => (hv i (Set.mem_univ i)).symm
  subst u
  constructor
  · intro i j
    simp only [coords,inner_conj_symm]
    rw [v.sum_inner_mul_inner]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  · intro i j
    simp only [coords,inner_conj_symm]
    simp_rw [mul_comm (ip (b _) (v i))]
    rw [b.sum_inner_mul_inner,orthonormal_iff_ite.mp v.orthonormal]
    simp [eq_comm]

omit [CompleteSpace E] in
theorem coord_average (hd : Module.finrank 𝕜 E = d)
    {f : Vec 𝕜 d → ℝ} (hf : @Measurable _ _ (borel _) _ f)
    {t : ℝ} (h : basisMean 𝕜 (f ∘ coords b) t) : Finite.basisAverage f t := by
  classical
  letI := borel (N → E)
  letI : BorelSpace (N → E) := ⟨rfl⟩
  let B := {U : Square 𝕜 d // Quotient.Basis U}
  letI := borel B
  letI : BorelSpace B := ⟨rfl⟩
  letI := borel (Vec 𝕜 d)
  letI : BorelSpace (Vec 𝕜 d) := ⟨rfl⟩
  obtain ⟨μ,hprob,ho,hi,ht⟩ := h
  let e := finCongr hd
  let M := fun u : N → E => fun i => coords b (u (e.symm i))
  have cm : Continuous M := by
    unfold M coords
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_const.inner (continuous_apply _)
  let S : Set (N → E) := {u | Orthonormal 𝕜 u}
  have ms : MeasurableSet S := by
    apply IsClosed.measurableSet
    simp only [S,orthonormal_iff_ite,Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  let k : S → B := fun u => ⟨M u.val,coord_basis b hd
    ((show Orthonormal 𝕜 u.val from u.property).comp e.symm e.symm.injective)⟩
  have mk : Measurable k :=
    (Continuous.subtype_mk (cm.comp continuous_subtype_val) _).measurable
  let b₀ : B := ⟨_,coord_basis b hd b.orthonormal⟩
  let K : (N → E) → B := fun u => if hu : u ∈ S then k ⟨u,hu⟩ else b₀
  have mK : Measurable K :=
    mk.dite (measurable_const (a := b₀)) ms
  let F : B → ℝ := fun U => ∑ i, f (U.val i)
  have mF : Measurable F := Finset.measurable_sum _ fun i _ =>
    (show Measurable f from hf).comp ((continuous_apply i).comp continuous_subtype_val).measurable
  have he : F ∘ K =ᵐ[μ] fun u => ∑ i, (f ∘ coords b) (u i) := by
    filter_upwards [ho] with u hu
    rw [Function.comp_apply,show K u = k ⟨u,hu⟩ from dif_pos (show u ∈ S from hu)]
    exact Equiv.sum_comp e.symm (fun i => (f ∘ coords b) (u i))
  refine ⟨μ.map K,isProbabilityMeasure_map mK.aemeasurable,
    (integrable_map_measure mF.aestronglyMeasurable mK.aemeasurable).mpr (hi.congr he.symm),?_⟩
  change (∫ U, F U ∂μ.map K) = _
  rw [integral_map mK.aemeasurable mF.aestronglyMeasurable]
  exact (integral_congr_ae he).trans ht

theorem grouped_remainder [MeasurableSpace E] [BorelSpace E]
    {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ip x w = 0)
    {f : E → ℝ} (hp : Phase f 𝕜) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (p : Plan) (hd : p.d = Module.finrank 𝕜 E) :
    basisMean 𝕜 f ((p.z:ℝ) * profile 𝕜 x w f 0 +
      (p.j * (∫ t, profile 𝕜 x w f t ∂Beta.law (p.a+1) ((D-1)*p.a)) +
       p.r * (∫ t, profile 𝕜 x w f t ∂Beta.law p.a ((D-1)*p.a+1)))) := by
  have hj : 2 ≤ p.j := by
    unfold Plan.j
    rcases p.valid with ⟨hn,h⟩ | ⟨hn,h⟩ <;> rw [hn] <;> omega
  have hn : 0 < p.n := by have := p.valid; omega
  have ha : 0 < p.a := by unfold Plan.a; positivity
  have hsum : (p.j + p.r) + p.z = Module.finrank 𝕜 E := by have := p.slots.1; omega
  let e : (Fin p.j ⊕ Fin p.r) ≃ Fin (p.j + p.r) := finSumFinEquiv
  let s : Fin (p.j+p.r) → ℝ := fun i =>
    Sum.elim (fun _ => p.a+1) (fun _ => p.a) (e.symm i)
  have hs (i) : 0 < s i := by
    unfold s
    cases e.symm i <;> simp <;> linarith
  have ht : Dirichlet.total s = D * p.a + 1 := by
    unfold Dirichlet.total
    rw [← Equiv.sum_comp e s,Fintype.sum_sum_type]
    simp only [s,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hq : (p.r:ℝ) + ((p.n:ℝ)+1)*p.j = D + (p.n:ℝ) := by
      rw [← hd]
      exact_mod_cast Nat.mod_add_div (p.d+p.n) (p.n+1)
    have hn' : (p.n:ℝ) ≠ 0 := by positivity
    unfold Plan.a
    field_simp
    linarith
  have h := dirichlet_basis hx hw ho hp hf hb hsum (by omega) s hs
  rw [← Equiv.sum_comp e (fun i =>
    ∫ t, profile 𝕜 x w f t ∂Beta.law (s i) (Dirichlet.total s - s i)),
    Fintype.sum_sum_type,ht] at h
  have h1 : D*p.a+1-(p.a+1) = (D-1)*p.a := by ring
  have h2 : D*p.a+1-p.a = (D-1)*p.a+1 := by ring
  simp only [s,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h1,h2] at h
  exact h

structure FullOrbit {d : ℕ} (f : Vec 𝕜 d → ℝ) (n : ℕ)
    extends Finite.Orbit f (1/(n:ℝ)) where
  bounded_all : ∃ C : ℝ, ∀ x t, |h x t| ≤ C
  mixture : ∀ p : Plan, p.d = d → p.n = n → ∀ x, UnitVec x →
    Finite.basisAverage f ((p.z:ℝ)*h x 0 +
      ((p.j:ℝ)*(∫ t, h x t ∂Beta.law (p.a+1) (((d:ℝ)-1)*p.a)) +
       (p.r:ℝ)*(∫ t, h x t ∂Beta.law p.a (((d:ℝ)-1)*p.a+1))))
  simplex : ∀ x, UnitVec x → ∀ {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (q : Ω → Fin d → ℝ),
    Measurable q → (∀ a i, 0 ≤ q a i) → (∀ a, ∑ i, q a i = 1) →
    Finite.basisAverage f (∑ i, ∫ a, h x (q a i) ∂ν)

theorem average_congr {f g : Vec 𝕜 d → ℝ} (he : ∀ x, UnitVec x → f x = g x)
    {t : ℝ} (h : Finite.basisAverage f t) : Finite.basisAverage g t := by
  have hsum : (fun U : {U : Square 𝕜 d // Quotient.Basis U} => ∑ i, f (U.val i)) =
      (fun U => ∑ i, g (U.val i)) :=
    funext fun U => Finset.sum_congr rfl fun i _ => he _ (row_unit U.property i)
  obtain ⟨μ,hp,hi,ht⟩ := h
  refine ⟨μ,hp,?_,?_⟩
  · rw [← hsum]; exact hi
  · exact (congrArg (fun F => ∫ U, F U ∂μ) hsum).symm.trans ht


set_option maxHeartbeats 900000 in
include b in
theorem orbit_data {n : ℕ} (hd : Module.finrank 𝕜 E = d) (hd2 : 2 ≤ d)
    (hl : AxisLaw 𝕜 E n) {g : Vec 𝕜 d → ℝ} (hg : Finite.BorelRay g) :
    Nonempty (FullOrbit g n) := by
  classical
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := borel (Vec 𝕜 d)
  letI : BorelSpace (Vec 𝕜 d) := ⟨rfl⟩
  obtain ⟨mg,⟨C,hC₀⟩,phase⟩ := hg
  let S : Set (Vec 𝕜 d) := {x | UnitVec x}
  have ms : MeasurableSet S := by
    exact (isClosed_eq (continuous_finset_sum _ fun i _ =>
      (continuous_apply i).norm.pow 2) continuous_const).measurableSet
  let f := S.indicator g
  have hf : Measurable f := (show Measurable g from mg).indicator ms
  have heq (x) (hx : UnitVec x) : f x = g x := Set.indicator_of_mem (show x ∈ S from hx) g
  have hb (x) : |f x| ≤ |C| := by
    by_cases hx : x ∈ S
    · rw [heq x hx]
      exact (hC₀ x hx).trans (le_abs_self _)
    rw [show f x = 0 by simp [f,hx],abs_zero]
    exact abs_nonneg _
  have hp : Phase f 𝕜 := by
    intro z hz x
    have h : z • x ∈ S ↔ x ∈ S := by
      simp [S,UnitVec,Pi.smul_apply,norm_smul,hz]
    by_cases hx : x ∈ S
    · rw [heq _ (h.mpr hx),heq _ hx]
      exact phase x hx z hz
    simp [f,Set.indicator,h,hx]
  obtain ⟨a,ha,hβ⟩ := hl
  let μ := sphere 𝕜 a
  let F := f ∘ coords b
  have hm : Measurable F := (show Measurable f from hf).comp
    (show Continuous (coords b) from continuous_pi fun i =>
      continuous_const.inner continuous_id).measurable
  have hF : Phase F 𝕜 := by
    intro z hz y
    have he : coords b (z • y) = z • coords b y := by
      funext i
      exact inner_smul_right _ _ _
    exact (congrArg f he).trans (hp z hz _)
  have hC (y) : |F y| ≤ |C| := hb _
  have hi := Representation.weighted_integrable (𝕜 := 𝕜)
    hm.aestronglyMeasurable (support (𝕜 := 𝕜) ha) (Filter.Eventually.of_forall hC)
  obtain ⟨T,hT,hq⟩ := Representation.moment_operator hi
  obtain ⟨A,hA,hA'⟩ := matrix_representation b T hT
  have hd' : 2 ≤ Module.finrank 𝕜 E := by omega
  have hex (y : E) : ∃ w : E, ‖y‖ = 1 → ‖w‖ = 1 ∧ ip y w = 0 := by
    by_cases hy : ‖y‖ = 1
    · obtain ⟨w,hw,ho⟩ := perpendicular hd' hy
      exact ⟨w,fun _ => ⟨hw,ho⟩⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose W hW using hex
  let H := fun x => profile 𝕜 (realize b x) (W (realize b x)) F
  have he (x) (hx : UnitVec x) :
      μ.map (height 𝕜 (realize b x)) = Beta.base d (1/(n:ℝ)) := by
    rw [one_axis ha (realize_unit b hx)]
    rw [hd] at hβ
    exact hβ
  refine ⟨{ h := H
            measurable := fun x _ => profile_measurable _ _ hm
            bounded := fun x _ => ⟨|C|,fun t _ => profile_bound _ _ hC t⟩
            bounded_all := ⟨|C|,fun x t => profile_bound _ _ hC t⟩
            m := ∫ y, F y ∂μ
            A := A
            matrix := hA
            mean := ?_
            moment := ?_
            axis := ?_
            haar := ?_
            mixture := ?_
            simplex := ?_ }⟩
  · intro x hx
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    have h := disintegrate hy hw ho ha hF hm hC (b := fun _ => 1)
      measurable_const (B := 1) (fun _ _ => by simp)
    rw [← he x hx]
    simpa only [one_mul] using h
  · intro x hx
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    rw [← he x hx,hA',hq]
    exact disintegrate hy hw ho ha hF hm hC (b := fun t => t) measurable_id
      (B := 1) (fun t ht => by rw [abs_of_nonneg ht.1]; exact ht.2)
  · intro x hx
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    have h := axis_basis hy hw ho hF hm hC ⟨0,by omega⟩
    rw [show F (realize b x) = g x from (congrArg f (coords_realize b x)).trans (heq x hx),hd] at h
    exact average_congr heq (coord_average b hd hf h)
  · have h := haar_basis (𝕜 := 𝕜) ha hm hC
    rw [hd] at h
    exact average_congr heq (coord_average b hd hf h)
  · intro p hpd _ x hx
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    have h := grouped_remainder hy hw ho hF hm hC p (hpd.trans hd.symm)
    rw [hd] at h
    exact average_congr heq (coord_average b hd hf h)
  · intro x hx Ω mΩ ν hν q mq nq sq
    have hy := realize_unit b hx
    obtain ⟨hw,ho⟩ := hW _ hy
    let e := finCongr hd
    have h := basis_marginals (ν := ν) hy hw ho hF hm hC
      (fun a i => q a (e i)) (fun i => (measurable_pi_apply _).comp mq)
      (fun a i => nq _ _) (fun a => (Equiv.sum_comp e (q a)).trans (sq a))
    rw [← Equiv.sum_comp e (fun j => ∫ a, H x (q a j) ∂ν)]
    exact average_congr heq (coord_average b hd hf h)
end MatrixModel

open ProjectiveMomentLifting.Quotient

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem unconditional_geometries {n : ℕ} (hn : GammaRatio.shape 𝕜 = 1 / (n : ℝ)) :
    Sphere.Geometries 𝕜 E n := by
  apply geometries
  intro V _ _ hd _
  exact Dirichlet.axis (by omega) hn

theorem real_geometries (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Sphere.Geometries ℝ H 2 :=
  unconditional_geometries Dirichlet.real_shape

theorem complex_geometries (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Sphere.Geometries ℂ H 1 :=
  unconditional_geometries Dirichlet.complex_shape

theorem finite_orbit {d n : ℕ} (hd : 2 ≤ d) (hn : GammaRatio.shape 𝕜 = 1 / (n : ℝ))
    (f : Vec 𝕜 d → ℝ) (hf : Finite.BorelRay f) : Nonempty (FullOrbit f n) := by
  have h : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) = d := finrank_euclideanSpace_fin
  exact orbit_data (EuclideanSpace.basisFun _ 𝕜) h hd
    (Dirichlet.axis (by rw [h];exact hd) hn) hf

theorem finite_grouping (p : Plan) (hn : GammaRatio.shape 𝕜 = 1 / (p.n : ℝ))
    (f : Vec 𝕜 p.d → ℝ) (hf : Finite.BorelRay f) : Nonempty (Finite.Grouping p f) := by
  obtain ⟨o⟩ := finite_orbit (by have := p.valid; omega) hn f hf
  exact ⟨⟨o.toOrbit,o.mixture p rfl rfl⟩⟩

theorem real_grouping (p : Plan) (hn : p.n = 2)
    (f : Vec ℝ p.d → ℝ) (hf : Finite.BorelRay f) : Nonempty (Finite.Grouping p f) :=
  finite_grouping p (by rw [hn];exact Dirichlet.real_shape) f hf

theorem complex_grouping (p : Plan) (hn : p.n = 1)
    (f : Vec ℂ p.d → ℝ) (hf : Finite.BorelRay f) : Nonempty (Finite.Grouping p f) :=
  finite_grouping p (by rw [hn];exact Dirichlet.complex_shape) f hf

theorem grouped_quotient (𝕜 : Type*) [RCLike 𝕜] (p : Plan)
    (hn : GammaRatio.shape 𝕜 = 1 / (p.n : ℝ)) :
    3/2 ≤ Finite.Cquot 𝕜 p.d ∧ Finite.Cquot 𝕜 p.d ≤ 1+p.L ∧ Finite.Cquot 𝕜 p.d ≤ 4 :=
  Finite.grouped_quotient 𝕜 p (finite_grouping p hn)


namespace FullOrbit
variable {d n : ℕ} {f : Vec 𝕜 d → ℝ} (o : FullOrbit f n)
  {x : Vec 𝕜 d} (hx : UnitVec x)
include hx

theorem deterministic (q : Fin d → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
    Finite.basisAverage f (∑ i, o.h x (q i)) := by
  simpa using o.simplex x hx (Measure.dirac (0:ℝ)) (fun _ => q)
    measurable_const (fun _ => hn) (fun _ => hs)

theorem padded {j : ℕ} (hj : j ≤ d) (q : Fin j → ℝ) (hn : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) :
    Finite.basisAverage f ((∑ i, o.h x (q i)) + ((d:ℝ)-j)*o.h x 0) := by
  let e : (Fin j ⊕ Fin (d-j)) ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  let p := fun i => Sum.elim q (fun _ => (0:ℝ)) (e.symm i)
  have hp (i) : 0 ≤ p i := by
    unfold p
    cases e.symm i with
    | inl k => exact hn k
    | inr k => exact le_rfl
  have he : ∑ i, p i = 1 := by
    rw [← Equiv.sum_comp e p,Fintype.sum_sum_type]
    simp [p,hs]
  have h := o.deterministic hx p hp he
  rw [← Equiv.sum_comp e (fun i => o.h x (p i)), Fintype.sum_sum_type] at h
  simpa [p,Nat.cast_sub hj] using h

theorem list_average (l : List ℝ) (hl : l.length ≤ d)
    (hn : ∀ t ∈ l, 0 ≤ t) (hs : l.sum = 1) :
    Finite.basisAverage f ((l.map (o.h x)).sum + ((d:ℝ)-l.length)*o.h x 0) := by
  have he : (l.map (o.h x)).sum = ∑ i, o.h x (l.get i) := by
    simpa only [List.ofFn_get, List.map_ofFn,List.sum_ofFn,Function.comp_apply] using
      congrArg List.sum (List.map_ofFn l.get (o.h x))
  rw [he]
  exact o.padded hx hl l.get (fun i => hn _ (l.get_mem i))
    (by rw [← List.sum_ofFn,List.ofFn_get,hs])

theorem simplex_ae {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (q : Ω → Fin d → ℝ) (hm : Measurable q)
    (hs : ∀ᵐ a ∂ν, (∀ i, 0 ≤ q a i) ∧ ∑ i, q a i = 1) :
    Finite.basisAverage f (∑ i, ∫ a, o.h x (q a i) ∂ν) := by
  classical
  let S : Set Ω := {a | (∀ i, 0 ≤ q a i) ∧ ∑ i, q a i = 1}
  have ms : MeasurableSet S := by
    unfold S
    rw [Set.setOf_and,Set.setOf_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
      ((measurable_pi_apply i).comp hm)).inter
      ((Dirichlet.measurable_total.comp hm) (measurableSet_singleton 1))
  obtain ⟨a₀,ha⟩ := hs.exists
  let p := fun a => if a ∈ S then q a else q a₀
  have mp : Measurable p := Measurable.ite ms hm measurable_const
  have hp (a) : (∀ i, 0 ≤ p a i) ∧ ∑ i, p a i = 1 := by
    unfold p
    split
    next h => exact h
    next => exact ha
  have he (i) : (∫ a, o.h x (q a i) ∂ν) = ∫ a, o.h x (p a i) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hs] with a ha'
    rw [show p a = q a from if_pos (show a ∈ S from ha')]
  simp_rw [he]
  exact o.simplex x hx ν p mp (fun a => (hp a).1) (fun a => (hp a).2)

theorem simplex_integral {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (q : Ω → Fin d → ℝ) (hm : Measurable q)
    (hs : ∀ᵐ a ∂ν, (∀ i, 0 ≤ q a i) ∧ ∑ i, q a i = 1) :
    Finite.basisAverage f (∫ a, ∑ i, o.h x (q a i) ∂ν) := by
  obtain ⟨C,hC⟩ := o.bounded_all
  have hi (i : Fin d) (_ : i ∈ Finset.univ) : Integrable (fun a => o.h x (q a i)) ν :=
    bounded_integral ((o.measurable x hx).comp ((measurable_pi_apply i).comp hm))
      (fun _ => hC x _)
  rw [integral_finset_sum _ hi]
  exact o.simplex_ae hx ν q hm hs
end FullOrbit

section MovingAxis
variable [MeasurableSpace E] [BorelSpace E]

/-- One reference stabilizer supplies the randomness at every axis. -/
def sample (a w x : E) (t : ℝ) (u : fixer 𝕜 a) : E :=
  turn 𝕜 a x (u.val.val (meridian 𝕜 a w t))

omit [CompleteSpace E] in
theorem measurable_turn {X : Type*} [MeasurableSpace X] {l r y : X → E}
    (hl : Measurable l) (hr : Measurable r) (hy : Measurable y) :
    Measurable (fun p => turn 𝕜 (l p) (r p) (y p)) := by
  letI := FiniteDimensional.proper 𝕜 E
  letI := borel 𝕜
  letI : BorelSpace 𝕜 := ⟨rfl⟩
  have mi {g k : X → E} (hg : Measurable g) (hk : Measurable k) :
      Measurable fun a => ip (g a) (k a) :=
    (continuous_fst.inner continuous_snd).measurable.comp (hg.prodMk hk)
  exact hy.sub (((mi (hl.sub hr) hy).div (mi (hl.sub hr) hl)).smul (hl.sub hr))

theorem sample_measurable (a w : E) :
    Measurable (fun p : (E × ℝ) × fixer 𝕜 a => sample a w p.1.1 p.1.2 p.2) := by
  letI := FiniteDimensional.proper 𝕜 E
  exact measurable_turn measurable_const (measurable_fst.comp measurable_fst)
    ((action_cont a).measurable.comp
      (((meridian_cont a w).measurable.comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd))

omit [MeasurableSpace E] [BorelSpace E] in
theorem sample_spec {a w x : E} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hx : ‖x‖ = 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (u : fixer 𝕜 a) :
    ‖sample a w x t u‖ = 1 ∧ height 𝕜 x (sample a w x t u) = t := by
  obtain ⟨hn,he⟩ := meridian_spec ha hw ho ht
  let v := rotation 𝕜 (ha.trans hx.symm)
  let y := meridian 𝕜 a w t
  change ‖v.val (u.val.val y)‖ = 1 ∧ height 𝕜 x (v.val (u.val.val y)) = t
  constructor
  · rw [unitary.norm_map,unitary.norm_map]
    exact hn
  · have h : ip x (v.val (u.val.val y)) = ip a y := by
      rw [← show v.val a = x from rotation_self _,unitary.inner_map_map,
        ← unitary.inner_map_map u.val a y,show u.val.val a = a from u.property]
    rw [height,h]
    exact he

def latitude (a w x : E) (t : ℝ) : Measure E :=
  (uniform (fixer 𝕜 a)).map (sample (𝕜 := 𝕜) a w x t)

theorem sample_fixed (a w x : E) (t : ℝ) : Measurable (sample (𝕜 := 𝕜) a w x t) :=
  (sample_measurable a w).comp ((measurable_const (a := (x,t))).prodMk measurable_id)

instance latitude_probability (a w x : E) (t : ℝ) :
    IsProbabilityMeasure (latitude (𝕜 := 𝕜) a w x t) :=
  isProbabilityMeasure_map (sample_fixed _ _ _ _).aemeasurable

theorem latitude_support {a w x : E} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hx : ‖x‖ = 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᵐ y ∂latitude (𝕜 := 𝕜) a w x t, ‖y‖ = 1 ∧ height 𝕜 x y = t := by
  apply (ae_map_iff (sample_fixed a w x t).aemeasurable
    ((isClosed_eq continuous_norm continuous_const).measurableSet.inter
      (isClosed_eq (height_cont x) continuous_const).measurableSet)).mpr
  exact Filter.Eventually.of_forall (sample_spec ha hw ho hx ht)

theorem latitude_measurable (a w : E) {s : Set E} (hs : MeasurableSet s) :
    Measurable (fun p : E × ℝ => latitude (𝕜 := 𝕜) a w p.1 p.2 s) := by
  have h (p : E × ℝ) :
      latitude (𝕜 := 𝕜) a w p.1 p.2 s =
      ∫⁻ u, s.indicator (fun _ => (1:ENNReal)) (sample a w p.1 p.2 u)
        ∂uniform (fixer 𝕜 a) := by
    rw [← lintegral_map (measurable_const.indicator hs) (sample_fixed _ _ _ _),
      lintegral_indicator hs]
    simp [latitude]
  simp_rw [h]
  exact Measurable.lintegral_prod_right
    ((measurable_const.indicator hs).comp (sample_measurable a w))

theorem latitude_disintegration {n : ℕ} (hd : 2 ≤ Module.finrank 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1 / (n : ℝ))
    {a w x : E} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hx : ‖x‖ = 1) {f : E → ℝ} (hf : Measurable f)
    (hp : Phase f 𝕜) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    {b : ℝ → ℝ} (hm : Measurable b) {B : ℝ} (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ B) :
    (∫ t, b t * (∫ y, f y ∂latitude (𝕜 := 𝕜) a w x t) ∂Beta.base D (1/(n:ℝ))) =
      ∫ y, b (height 𝕜 x y) * f y ∂sphere 𝕜 a := by
  let v := rotation 𝕜 (ha.trans hx.symm)
  let F := fun y => f (v.val y)
  have hv := v.val.continuous.measurable
  have hF : Phase F 𝕜 := by
    intro z hz y
    unfold F
    rw [map_smul,hp z hz]
  have he (t : ℝ) : (∫ y, f y ∂latitude (𝕜 := 𝕜) a w x t) = profile 𝕜 a w F t := by
    rw [latitude,integral_map (sample_fixed a w x t).aemeasurable hf.aestronglyMeasurable]
    rfl
  let i : N := ⟨0,by omega⟩
  obtain ⟨u,hu⟩ := Positive.basis_through (𝕜 := 𝕜) (by simp) i ha
  have hlat := Dirichlet.sphere_marginal u ha (by simpa using hd) i
  rw [hu,Fintype.card_fin,hn] at hlat
  simp_rw [he]
  rw [← hlat,disintegrate ha hw ho ha hF (hf.comp hv) (fun y => hb _) hm hB]
  have hi : Measurable (fun y => b (height 𝕜 x y) * f y) :=
    (hm.comp (height_cont x).measurable).mul hf
  have h := integral_map (μ := sphere 𝕜 a) hv.aemeasurable hi.aestronglyMeasurable
  rw [invariant] at h
  rw [h]
  have eq (y : E) : height 𝕜 x (v.val y) = height 𝕜 a y := by
    rw [height,← show v.val a = x from rotation_self _,unitary.inner_map_map]
    rfl
  simp_rw [eq]
  rfl

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)

def rootVector (p : ι → ℝ) : E := ∑ i, (Real.sqrt (p i) : 𝕜) • b i

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [FiniteDimensional 𝕜 E] in
theorem root_spec {p : ι → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ‖rootVector b p‖ = 1 ∧ ∀ i, height 𝕜 (rootVector b p) (b i) = p i := by
  have hi (i : ι) : ‖ip (b i) (rootVector b p)‖^2 = p i := by
    rw [rootVector,b.orthonormal.inner_right_sum _ (Finset.mem_univ i)]
    simp [Real.sq_sqrt (hn i)]
  have h := b.sum_sq_norm_inner (rootVector b p)
  simp_rw [hi,hs] at h
  exact ⟨by nlinarith [norm_nonneg (rootVector b p)],fun i => by
    rw [height,norm_inner_symm]; exact hi i⟩

/-- All columns share one random element of the reference stabilizer. -/
def frameSample (a x : E) (p : ι → ℝ) (u : fixer 𝕜 a) (i : ι) : E :=
  turn 𝕜 a x (u.val.val (turn 𝕜 (rootVector b p) a (b i)))

theorem frame_measurable (a : E) :
    Measurable (fun z : (E × (ι → ℝ)) × fixer 𝕜 a =>
      frameSample b a z.1.1 z.1.2 z.2) := by
  letI := FiniteDimensional.proper 𝕜 E
  have hr : Continuous (rootVector b) := by
    unfold rootVector
    fun_prop
  refine measurable_pi_lambda _ fun i => ?_
  exact measurable_turn measurable_const (measurable_fst.comp measurable_fst)
    ((action_cont a).measurable.comp
      ((measurable_turn (𝕜 := 𝕜) (hr.measurable.comp (measurable_snd.comp measurable_fst))
        measurable_const measurable_const).prodMk measurable_snd))

def frameLaw (a x : E) (p : ι → ℝ) : Measure (ι → E) :=
  (uniform (fixer 𝕜 a)).map (frameSample b a x p)

theorem frame_fixed (a x : E) (p : ι → ℝ) : Measurable (frameSample b a x p) :=
  (frame_measurable b a).comp ((measurable_const (a := (x,p))).prodMk measurable_id)

instance frame_probability (a x : E) (p : ι → ℝ) :
    IsProbabilityMeasure (frameLaw b a x p) :=
  isProbabilityMeasure_map (frame_fixed b _ _ _).aemeasurable

theorem frame_kernel (a : E) {s : Set (ι → E)} (hs : MeasurableSet s) :
    Measurable (fun z : E × (ι → ℝ) => frameLaw b a z.1 z.2 s) := by
  have h (z : E × (ι → ℝ)) :
      frameLaw b a z.1 z.2 s =
      ∫⁻ u, s.indicator (fun _ => (1:ENNReal)) (frameSample b a z.1 z.2 u)
        ∂uniform (fixer 𝕜 a) := by
    rw [← lintegral_map (measurable_const.indicator hs) (frame_fixed b _ _ _),
      lintegral_indicator hs]
    simp [frameLaw]
  simp_rw [h]
  exact Measurable.lintegral_prod_right
    ((measurable_const.indicator hs).comp (frame_measurable b a))

theorem frame_support [DecidableEq ι] {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    {p : ι → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∀ᵐ v ∂frameLaw b a x p, Orthonormal 𝕜 v ∧ ∀ i, height 𝕜 x (v i) = p i := by
  letI := FiniteDimensional.proper 𝕜 E
  have hclosed : IsClosed {v : ι → E | Orthonormal 𝕜 v} := by
    simp only [orthonormal_iff_ite,Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have hm : MeasurableSet {v : ι → E | Orthonormal 𝕜 v ∧ ∀ i, height 𝕜 x (v i) = p i} := by
    rw [Set.setOf_and,Set.setOf_forall]
    exact hclosed.measurableSet.inter (MeasurableSet.iInter fun i =>
      (isClosed_eq ((height_cont x).comp (continuous_apply i)) continuous_const).measurableSet)
  apply (ae_map_iff (frame_fixed b a x p).aemeasurable hm).mpr
  filter_upwards with u
  obtain ⟨hy,he⟩ := root_spec b hn hs
  let v := rotation 𝕜 (ha.trans hx.symm)
  let r := rotation 𝕜 (hy.trans ha.symm)
  refine ⟨rotate_basis (rotate_basis (rotate_basis b.orthonormal r) u.val) v,?_⟩
  intro i
  have h : ip x (v.val (u.val.val (r.val (b i)))) = ip (rootVector b p) (b i) := by
    rw [← show v.val a = x from rotation_self _,unitary.inner_map_map]
    calc
      _ = ip a (r.val (b i)) := by
        rw [← unitary.inner_map_map u.val a (r.val (b i)),show u.val.val a = a from u.property]
      _ = _ := by
        rw [← show r.val (rootVector b p) = a from rotation_self _,unitary.inner_map_map]
  change ‖ip x (v.val (u.val.val (r.val (b i))))‖^2 = _
  rw [h]
  exact he i

theorem column_integral {a w x : E} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hx : ‖x‖ = 1) {p : ι → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {f : E → ℝ} (hf : Measurable f) (hp : Phase f 𝕜) (i : ι) :
    (∫ z, f (z i) ∂frameLaw b a x p) =
      ∫ y, f y ∂latitude (𝕜 := 𝕜) a w x (p i) := by
  obtain ⟨hy,he⟩ := root_spec b hn hs
  let v := rotation 𝕜 (ha.trans hx.symm)
  let r := rotation 𝕜 (hy.trans ha.symm)
  let F := fun y => f (v.val y)
  have hF : Phase F 𝕜 := by
    intro c hc y
    unfold F
    rw [map_smul,hp c hc]
  have h : height 𝕜 a (r.val (b i)) = p i := by
    rw [height,← show r.val (rootVector b p) = a from rotation_self _,unitary.inner_map_map]
    exact he i
  have hm : Measurable (fun z : ι → E => f (z i)) := hf.comp (measurable_pi_apply i)
  rw [frameLaw,integral_map (frame_fixed b a x p).aemeasurable hm.aestronglyMeasurable,
    latitude,integral_map (sample_fixed a w x (p i)).aemeasurable hf.aestronglyMeasurable]
  have eq := profile_eq ha hw ho hF ((unitary.norm_map r (b i)).trans (b.norm_eq_one i))
  rw [h] at eq
  exact eq.symm

/-- After passage to any measurable phase-invariant observable, the
column law is exactly the latitude law, including both endpoints. -/
theorem column_law {a w x : E} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (ho : ip a w = 0)
    (hx : ‖x‖ = 1) {p : ι → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {Y : Type*} [MeasurableSpace Y] {r : E → Y} (hr : Measurable r)
    (hp : ∀ (c : 𝕜), ‖c‖ = 1 → ∀ y, r (c • y) = r y) (i : ι) :
    (frameLaw b a x p).map (fun z => r (z i)) =
      (latitude (𝕜 := 𝕜) a w x (p i)).map r := by
  ext s h
  let g : Y → ℝ := s.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator h
  have hm : Measurable (fun z : ι → E => r (z i)) := hr.comp (measurable_pi_apply i)
  have he : (∫ y, g y ∂(frameLaw b a x p).map (fun z => r (z i))) =
      ∫ y, g y ∂(latitude (𝕜 := 𝕜) a w x (p i)).map r := by
    rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,
      integral_map hr.aemeasurable hg.aestronglyMeasurable]
    exact column_integral b ha hw ho hx hn hs (hg.comp hr)
      (fun c hc y => congrArg g (hp c hc y)) i
  haveI := isProbabilityMeasure_map (μ := frameLaw b a x p) hm.aemeasurable
  haveI := isProbabilityMeasure_map (μ := latitude (𝕜 := 𝕜) a w x (p i)) hr.aemeasurable
  simp [g,integral_indicator h] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

end MovingAxis
end ProjectiveMomentLifting.OrbitLaw
