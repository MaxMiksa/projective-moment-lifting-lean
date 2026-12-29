import ProjectiveMomentLifting.Haar
import ProjectiveMomentLifting.GammaRatio
import Mathlib.MeasureTheory.Constructions.Pi

/-! Independent gamma arrays, grouping and normalization on finite simplices. -/

noncomputable section
open MeasureTheory Set
namespace ProjectiveMomentLifting.Dirichlet

variable {n : ℕ}

/-- The joint distribution before normalization. -/
def independent {ι : Type*} [Fintype ι] (a : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => GammaRatio.law (a i)

theorem independent_probability {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) : IsProbabilityMeasure (independent a) := by
  haveI : ∀ i, IsProbabilityMeasure (GammaRatio.law (a i)) :=
    fun i => GammaRatio.probability (ha i)
  unfold independent
  infer_instance

theorem positive {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∀ᵐ x ∂independent a, ∀ i, 0 < x i := by
  haveI : ∀ i, IsProbabilityMeasure (GammaRatio.law (a i)) :=
    fun i => GammaRatio.probability (ha i)
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun j => GammaRatio.law (a j)) (i := i)).eventually
    (GammaRatio.support (a i))

def total {ι : Type*} [Fintype ι] (x : ι → ℝ) := ∑ i, x i

theorem total_pos {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) : 0 < total a :=
  Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty

theorem measurable_total {ι : Type*} [Fintype ι] : Measurable (total (ι := ι)) :=
  Finset.univ.measurable_sum (fun i _ => measurable_pi_apply i)

def normalize {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) := x i / total x

theorem measurable_normalize {ι : Type*} [Fintype ι] : Measurable (normalize (ι := ι)) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).div measurable_total

def law {ι : Type*} [Fintype ι] (a : ι → ℝ) : Measure (ι → ℝ) :=
  (independent a).map normalize

theorem probability {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) : IsProbabilityMeasure (law a) := by
  haveI := independent_probability ha
  exact isProbabilityMeasure_map measurable_normalize.aemeasurable

theorem support {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∀ᵐ p ∂law a, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := by
  unfold law
  rw [ae_map_iff measurable_normalize.aemeasurable]
  swap
  · rw [setOf_and, setOf_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (measurable_total (measurableSet_singleton 1))
  filter_upwards [positive ha] with x hx
  refine ⟨fun i => div_pos (hx i) (total_pos hx), ?_⟩
  unfold normalize
  rw [← Finset.sum_div]
  exact div_self (total_pos hx).ne'

variable {a : Fin (n+1) → ℝ}

theorem isolate (ha : ∀ i, 0 < a i) (i : Fin (n+1)) :
    MeasurePreserving (fun x : Fin (n+1) → ℝ => (x i, fun j => x (i.succAbove j)))
      (independent a) ((GammaRatio.law (a i)).prod (independent (a ∘ i.succAbove))) := by
  haveI : ∀ i, IsProbabilityMeasure (GammaRatio.law (a i)) :=
    fun i => GammaRatio.probability (ha i)
  exact measurePreserving_piFinSuccAbove (α := fun _ => ℝ)
    (fun j => GammaRatio.law (a j)) i

theorem sum (ha : ∀ i, 0 < a i) :
    MeasurePreserving total (independent a) (GammaRatio.law (total a)) := by
  induction n with
  | zero =>
    have h := measurePreserving_piUnique (X := fun _ : Fin 1 => ℝ)
      (fun j => GammaRatio.law (a j))
    have e : (total (ι := Fin 1)) = fun x => x default := by
      funext x
      simp [total]
    rw [e]
    exact h
  | succ n ih =>
    let i : Fin (n+2) := 0
    let b := a ∘ i.succAbove
    have hb : ∀ j, 0 < b j := fun j => ha _
    haveI := GammaRatio.probability (ha i)
    haveI := independent_probability hb
    have h := ((MeasurePreserving.id (GammaRatio.law (a i))).prod (ih hb)).comp (isolate ha i)
    have k : MeasurePreserving (fun z : ℝ × ℝ => z.1 + z.2)
        ((GammaRatio.law (a i)).prod (GammaRatio.law (total b)))
        (GammaRatio.law (a i + total b)) :=
      ⟨measurable_fst.add measurable_snd, GammaRatio.sum (ha i) (total_pos hb)⟩
    have e : total (ι := Fin (n+2)) = fun x => x i + total (x ∘ i.succAbove) :=
      funext fun x => Fin.sum_univ_succAbove x i
    rw [e]
    exact k.comp h

/-- A selected coordinate and the sum of all remaining coordinates. -/
theorem pair {a : Fin (n+2) → ℝ} (ha : ∀ i, 0 < a i) (i : Fin (n+2)) :
    MeasurePreserving (fun x : Fin (n+2) → ℝ => (x i, total (x ∘ i.succAbove)))
      (independent a) ((GammaRatio.law (a i)).prod (GammaRatio.law (total a - a i))) := by
  have hb : ∀ j, 0 < (a ∘ i.succAbove) j := fun j => ha _
  haveI := GammaRatio.probability (ha i)
  haveI := independent_probability hb
  have e : total a - a i = total (a ∘ i.succAbove) := by
    unfold total
    rw [Fin.sum_univ_succAbove a i, add_sub_cancel_left]
    rfl
  rw [e]
  exact ((MeasurePreserving.id _).prod (sum hb)).comp (isolate ha i)

/-- The beta marginal is independent of the total mass. -/
theorem total_coordinate {a : Fin (n+2) → ℝ} (ha : ∀ i, 0 < a i) (i : Fin (n+2)) :
    MeasurePreserving (fun x => (total x, normalize x i)) (independent a)
      ((GammaRatio.law (total a)).prod (Beta.law (a i) (total a - a i))) := by
  have e : total (ι := Fin (n+2)) = fun x => x i + total (x ∘ i.succAbove) :=
    funext fun x => Fin.sum_univ_succAbove x i
  have hb : 0 < total a - a i := by
    rw [e, add_sub_cancel_left]
    exact total_pos fun j => ha _
  have h : MeasurePreserving GammaRatio.split
      ((GammaRatio.law (a i)).prod (GammaRatio.law (total a - a i)))
      ((GammaRatio.law (total a)).prod (Beta.law (a i) (total a - a i))) := by
    refine ⟨GammaRatio.measurable_split, ?_⟩
    rw [GammaRatio.joint (ha i) hb, add_sub_cancel]
  have k := h.comp (pair ha i)
  have eq : (fun x => (total x, normalize x i)) =
      GammaRatio.split ∘ (fun x => (x i, total (x ∘ i.succAbove))) := by
    funext x
    unfold normalize
    rw [e]
    rfl
  rw [eq]
  exact k

theorem marginal {a : Fin (n+2) → ℝ} (ha : ∀ i, 0 < a i) (i : Fin (n+2)) :
    (law a).map (fun p => p i) = Beta.law (a i) (total a - a i) := by
  haveI := GammaRatio.probability (total_pos ha)
  haveI := Beta.probability (ha i) (show 0 < total a - a i by
    unfold total
    rw [Fin.sum_univ_succAbove a i, add_sub_cancel_left]
    exact total_pos (a := a ∘ i.succAbove) fun j => ha _)
  have h := total_coordinate ha i
  rw [law, Measure.map_map (measurable_pi_apply i) measurable_normalize]
  change Measure.map (Prod.snd ∘ (fun x => (total x, normalize x i))) _ = _
  rw [← Measure.map_map measurable_snd h.measurable, h.map_eq,
    Measure.map_snd_prod, measure_univ, one_smul]

section Grouping

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {m : κ → ℕ}
    {w : ι → ℝ}

/-- A partition into nonempty, ordered groups, with no restriction on their sizes. -/
def group (e : (Σ i, Fin (m i + 1)) ≃ ι) (x : ι → ℝ) (i : κ) :=
  ∑ j, x (e ⟨i,j⟩)

omit [Fintype ι] [Fintype κ] in
theorem measurable_group (e : (Σ i, Fin (m i + 1)) ≃ ι) : Measurable (group e) :=
  measurable_pi_lambda _ fun _ => Finset.univ.measurable_sum fun _ _ => measurable_pi_apply _

omit [Fintype ι] [Fintype κ] in
theorem group_pos (hw : ∀ j, 0 < w j) (e : (Σ i, Fin (m i + 1)) ≃ ι) (i : κ) :
    0 < group e w i := Finset.sum_pos (fun _ _ => hw _) Finset.univ_nonempty

theorem group_total (e : (Σ i, Fin (m i + 1)) ≃ ι) (x : ι → ℝ) :
    total (group e x) = total x := by
  unfold total group
  rw [← Equiv.sum_comp e x, Fintype.sum_sigma]

theorem group_normalize (e : (Σ i, Fin (m i + 1)) ≃ ι) (x : ι → ℝ) :
    group e (normalize x) = normalize (group e x) := by
  funext i
  simp only [normalize, group_total, group, Finset.sum_div]

private def flatten (e : (Σ i, Fin (m i + 1)) ≃ ι)
    (x : (i : κ) → Fin (m i + 1) → ℝ) (j : ι) := x (e.symm j).1 (e.symm j).2

omit [Fintype ι] [Fintype κ] in
private theorem flatten_apply (e : (Σ i, Fin (m i + 1)) ≃ ι)
    (x : (i : κ) → Fin (m i + 1) → ℝ) (u : Σ i, Fin (m i + 1)) :
    flatten e x (e u) = x u.1 u.2 :=
  congrArg (fun z : Σ i, Fin (m i + 1) => x z.1 z.2) (e.symm_apply_apply u)

private theorem flatten_law (hw : ∀ j, 0 < w j) (e : (Σ i, Fin (m i + 1)) ≃ ι) :
    MeasurePreserving (flatten e)
      (Measure.pi fun i => independent (fun j => w (e ⟨i,j⟩))) (independent w) := by
  haveI : ∀ j, IsProbabilityMeasure (GammaRatio.law (w j)) :=
    fun j => GammaRatio.probability (hw j)
  haveI : ∀ i, IsProbabilityMeasure (independent (fun j => w (e ⟨i,j⟩))) :=
    fun i => independent_probability (fun j => hw _)
  have hf : Measurable (flatten e) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨hf, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  have he : flatten e ⁻¹' univ.pi s =
      univ.pi (fun i => univ.pi (fun j => s (e ⟨i,j⟩))) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h i j
      simpa only [flatten_apply] using h (e ⟨i,j⟩)
    · intro h j
      obtain ⟨⟨i,k⟩, rfl⟩ := e.surjective j
      rw [flatten_apply]
      exact h i k
  rw [he, Measure.pi_pi, ← Equiv.prod_comp e (fun j => GammaRatio.law (w j) (s j)),
    Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  exact Measure.pi_pi _ _

/-- The group sums are jointly independent, not just individually gamma-distributed. -/
theorem grouped (hw : ∀ j, 0 < w j) (e : (Σ i, Fin (m i + 1)) ≃ ι) :
    MeasurePreserving (group e) (independent w) (independent (group e w)) := by
  haveI : ∀ i, IsProbabilityMeasure (GammaRatio.law (group e w i)) :=
    fun i => GammaRatio.probability (group_pos hw e i)
  have h := measurePreserving_pi
    (fun i => independent (fun j => w (e ⟨i,j⟩)))
    (fun i => GammaRatio.law (group e w i))
    (f := fun i => total (ι := Fin (m i + 1))) (fun i => sum (fun j => hw _))
  have k := flatten_law hw e
  refine ⟨measurable_group e, ?_⟩
  rw [← k.map_eq, Measure.map_map (measurable_group e) k.measurable]
  have eq : group e ∘ flatten e = fun x i => total (x i) := by
    funext x i
    simp only [Function.comp_apply, group, flatten_apply, total]
  rw [eq]
  exact h.map_eq

theorem grouped_law (hw : ∀ j, 0 < w j) (e : (Σ i, Fin (m i + 1)) ≃ ι) :
    MeasurePreserving (group e) (law w) (law (group e w)) := by
  refine ⟨measurable_group e, ?_⟩
  unfold law
  rw [Measure.map_map (measurable_group e) measurable_normalize,
    show group e ∘ normalize = normalize ∘ group e from funext (group_normalize e),
    ← Measure.map_map measurable_normalize (measurable_group e), (grouped hw e).map_eq]

end Grouping

/-- Insert a first component and rescale a probability vector by the remaining mass. -/
def prepend (z : ℝ × (Fin n → ℝ)) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) z.1 (fun i => (1-z.1) * z.2 i)

theorem measurable_prepend : Measurable (prepend (n := n)) := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases with
  | zero => simpa only [prepend, Fin.cons_zero] using
      (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  | succ j =>
    simp only [prepend, Fin.cons_succ]
    fun_prop

theorem singleton {a : Fin 1 → ℝ} (ha : ∀ i, 0 < a i) :
    law a = Measure.dirac (fun _ => 1) := by
  haveI := independent_probability ha
  have h : normalize =ᵐ[independent a] (fun _ _ => (1 : ℝ)) := by
    filter_upwards [positive ha] with x hx
    funext i
    rw [normalize, show total x = x i by simp [total, show i = 0 by omega], div_self (hx i).ne']
  rw [law, Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

private theorem factor_step {a : Fin (n+2) → ℝ} (ha : ∀ i, 0 < a i)
    (ih : MeasurePreserving (fun x => (total x, normalize x))
      (independent (a ∘ Fin.succ))
      ((GammaRatio.law (total (a ∘ Fin.succ))).prod (law (a ∘ Fin.succ)))) :
    MeasurePreserving (fun x => (total x, normalize x)) (independent a)
      ((GammaRatio.law (total a)).prod
        (((Beta.law (a 0) (total (a ∘ Fin.succ))).prod (law (a ∘ Fin.succ))).map prepend)) := by
  let b := a ∘ Fin.succ
  have hb : ∀ j, 0 < b j := fun j => ha _
  have hp := total_pos hb
  haveI := independent_probability hb
  haveI := probability hb
  haveI := GammaRatio.probability (ha 0)
  haveI := GammaRatio.probability hp
  haveI := GammaRatio.probability (add_pos (ha 0) hp)
  haveI := Beta.probability (ha 0) hp
  have h₀ := isolate ha 0
  rw [Fin.succAbove_zero] at h₀
  have h₁ := ((MeasurePreserving.id (GammaRatio.law (a 0))).prod ih).comp h₀
  have h₂ := (MeasurePreserving.symm _ (measurePreserving_prodAssoc
    (GammaRatio.law (a 0)) (GammaRatio.law (total b)) (law b))).comp h₁
  have hs : MeasurePreserving GammaRatio.split
      ((GammaRatio.law (a 0)).prod (GammaRatio.law (total b)))
      ((GammaRatio.law (a 0 + total b)).prod (Beta.law (a 0) (total b))) :=
    ⟨GammaRatio.measurable_split, GammaRatio.joint (ha 0) hp⟩
  have h₃ := (hs.prod (MeasurePreserving.id (law b))).comp h₂
  have h₄ := (measurePreserving_prodAssoc _ _ _).comp h₃
  have hm : MeasurePreserving prepend ((Beta.law (a 0) (total b)).prod (law b))
      (((Beta.law (a 0) (total b)).prod (law b)).map prepend) := ⟨measurable_prepend, rfl⟩
  have h₅ := ((MeasurePreserving.id _).prod hm).comp h₄
  have et : total a = a 0 + total b := Fin.sum_univ_succ a
  rw [et]
  refine ⟨measurable_total.prodMk measurable_normalize, Eq.trans (Measure.map_congr ?_) h₅.map_eq⟩
  filter_upwards [positive ha] with x hx
  change (total x, normalize x) =
    (x 0 + total (x ∘ Fin.succ),
      prepend (x 0 / (x 0 + total (x ∘ Fin.succ)), normalize (x ∘ Fin.succ)))
  have ex : total x = x 0 + total (x ∘ Fin.succ) := Fin.sum_univ_succ x
  refine Prod.ext ex ?_
  funext i
  cases i using Fin.cases with
  | zero => simp only [prepend, Fin.cons_zero, normalize, ex]
  | succ j =>
    simp only [prepend, Fin.cons_succ, normalize, ex]
    have ht := total_pos (a := x ∘ Fin.succ) fun i => hx _
    have hu := add_pos (hx 0) ht
    change x j.succ / (x 0 + total (x ∘ Fin.succ)) =
      (1 - x 0 / (x 0 + total (x ∘ Fin.succ))) * (x j.succ / total (x ∘ Fin.succ))
    field_simp
    ring

private theorem identify (ha : ∀ i, 0 < a i) {ν : Measure (Fin (n+1) → ℝ)}
    [SFinite ν] (h : MeasurePreserving (fun x => (total x, normalize x)) (independent a)
      ((GammaRatio.law (total a)).prod ν)) : law a = ν := by
  haveI := GammaRatio.probability (total_pos ha)
  change Measure.map (Prod.snd ∘ (fun x => (total x, normalize x))) _ = _
  rw [← Measure.map_map measurable_snd h.measurable, h.map_eq, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- The complete normalized vector is independent of the total mass. -/
theorem joint (ha : ∀ i, 0 < a i) :
    MeasurePreserving (fun x => (total x, normalize x)) (independent a)
      ((GammaRatio.law (total a)).prod (law a)) := by
  induction n with
  | zero =>
    haveI := GammaRatio.probability (total_pos ha)
    rw [singleton ha, Measure.prod_dirac, ← (sum ha).map_eq,
      Measure.map_map (show Measurable (fun x : ℝ => (x, fun _ : Fin 1 => (1 : ℝ)))
        from measurable_id.prodMk measurable_const) measurable_total]
    refine ⟨measurable_total.prodMk measurable_normalize, Measure.map_congr ?_⟩
    filter_upwards [positive ha] with x hx
    refine Prod.ext rfl ?_
    funext i
    change normalize x i = 1
    rw [normalize, show total x = x i by simp [total, show i = 0 by omega], div_self (hx i).ne']
  | succ n ih =>
    have hb : ∀ j, 0 < (a ∘ Fin.succ) j := fun j => ha _
    haveI := probability hb
    haveI := Beta.probability (ha 0) (total_pos hb)
    have h := factor_step ha (ih hb)
    haveI := isProbabilityMeasure_map (μ := (Beta.law (a 0) (total (a ∘ Fin.succ))).prod
      (law (a ∘ Fin.succ))) measurable_prepend.aemeasurable
    rw [identify ha h]
    exact h

/-- A recursive sampler using independent beta fractions. -/
theorem stick_breaking {a : Fin (n+2) → ℝ} (ha : ∀ i, 0 < a i) :
    law a = ((Beta.law (a 0) (total (a ∘ Fin.succ))).prod (law (a ∘ Fin.succ))).map prepend := by
  have hb : ∀ j, 0 < (a ∘ Fin.succ) j := fun j => ha _
  haveI := probability hb
  haveI := Beta.probability (ha 0) (total_pos hb)
  haveI := isProbabilityMeasure_map (μ := (Beta.law (a 0) (total (a ∘ Fin.succ))).prod
    (law (a ∘ Fin.succ))) measurable_prepend.aemeasurable
  exact identify ha (factor_step ha (joint hb))

section Relabel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℝ}

/-- Reindexing a product distribution along a bijection. -/
theorem relabel (hw : ∀ i, 0 < w i) (e : κ ≃ ι) :
    MeasurePreserving (fun x => x ∘ e) (independent w) (independent (w ∘ e)) := by
  haveI : ∀ i, IsProbabilityMeasure (GammaRatio.law (w i)) :=
    fun i => GammaRatio.probability (hw i)
  haveI : ∀ i, IsProbabilityMeasure (GammaRatio.law ((w ∘ e) i)) :=
    fun i => GammaRatio.probability (hw _)
  have hf : Measurable (fun x : ι → ℝ => x ∘ e) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  refine ⟨hf, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  have he : (fun x : ι → ℝ => x ∘ e) ⁻¹' univ.pi s = univ.pi (s ∘ e.symm) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h i
      simpa using h (e.symm i)
    · intro h i
      specialize h (e i)
      rw [e.symm_apply_apply] at h
      exact h
  rw [he, independent, Measure.pi_pi,
    ← Equiv.prod_comp e (fun j => GammaRatio.law (w j) ((s ∘ e.symm) j))]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply]
  rw [e.symm_apply_apply]

theorem relabel_law (hw : ∀ i, 0 < w i) (e : κ ≃ ι) :
    MeasurePreserving (fun x => x ∘ e) (law w) (law (w ∘ e)) := by
  have h := relabel hw e
  refine ⟨h.measurable, ?_⟩
  have eq : (fun x : ι → ℝ => x ∘ e) ∘ normalize =
      normalize ∘ (fun x : ι → ℝ => x ∘ e) := by
    funext x i
    simp only [Function.comp_apply, normalize, total, Equiv.sum_comp e x]
  unfold law
  rw [Measure.map_map h.measurable measurable_normalize, eq,
    ← Measure.map_map measurable_normalize h.measurable, h.map_eq]

theorem marginal_of_card (hw : ∀ i, 0 < w i) (hc : 2 ≤ Fintype.card ι) (i : ι) :
    (law w).map (fun p => p i) = Beta.law (w i) (total w - w i) := by
  let n := Fintype.card ι - 2
  let e : Fin (n+2) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; unfold n; omega)
  have h := relabel_law hw e
  have hm := marginal (a := w ∘ e) (fun j => hw _) (e.symm i)
  rw [← h.map_eq, Measure.map_map (measurable_pi_apply _) h.measurable] at hm
  have he : total (w ∘ e) = total w := Equiv.sum_comp e w
  rw [he] at hm
  change (law w).map (fun p => p (e (e.symm i))) =
    Beta.law (w (e (e.symm i))) (total w - w (e (e.symm i))) at hm
  rw [e.apply_symm_apply] at hm
  exact hm

end Relabel

section Padding

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

/-- Zero slots and positive slots retain distinct labels. -/
def pad (z : ℕ) (x : ι → ℝ) : Fin z ⊕ ι → ℝ := Sum.elim (fun _ => 0) x

omit [Fintype ι] in
theorem measurable_pad (z : ℕ) : Measurable (pad (ι := ι) z) := by
  apply measurable_pi_lambda
  rintro (i | i)
  · exact measurable_const
  · exact measurable_pi_apply i

def padded (z : ℕ) (w : ι → ℝ) := (law w).map (pad z)

theorem padded_probability (hw : ∀ i, 0 < w i) (z : ℕ) : IsProbabilityMeasure (padded z w) := by
  haveI := probability hw
  exact isProbabilityMeasure_map (measurable_pad z).aemeasurable

theorem padded_support [Nonempty ι] (hw : ∀ i, 0 < w i) (z : ℕ) :
    ∀ᵐ p ∂padded z w, (∀ i, p (Sum.inl i) = 0) ∧
      (∀ i, 0 < p (Sum.inr i)) ∧ ∑ i, p i = 1 := by
  unfold padded
  rw [ae_map_iff (measurable_pad z).aemeasurable]
  · filter_upwards [support hw] with p hp
    refine ⟨fun i => rfl, hp.1, ?_⟩
    rw [Fintype.sum_sum_type]
    simp [pad, hp.2]
  · simp only [setOf_and, setOf_forall]
    exact (MeasurableSet.iInter fun i => (measurable_pi_apply (Sum.inl i))
      (measurableSet_singleton 0)).inter ((MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (measurable_pi_apply (Sum.inr i))).inter
          (measurable_total (measurableSet_singleton 1)))

theorem padded_zero (hw : ∀ i, 0 < w i) {z : ℕ} (i : Fin z) :
    (padded z w).map (fun p => p (Sum.inl i)) = Measure.dirac 0 := by
  haveI := probability hw
  rw [padded, Measure.map_map (measurable_pi_apply _) (measurable_pad z)]
  change (law w).map (fun _ => (0 : ℝ)) = _
  rw [Measure.map_const, measure_univ, one_smul]

theorem padded_marginal (hw : ∀ i, 0 < w i) (hc : 2 ≤ Fintype.card ι) (z : ℕ) (i : ι) :
    (padded z w).map (fun p => p (Sum.inr i)) = Beta.law (w i) (total w - w i) := by
  rw [padded, Measure.map_map (measurable_pi_apply _) (measurable_pad z)]
  exact marginal_of_card hw hc i

theorem remainder_pos (hw : ∀ i, 0 < w i) (hc : 2 ≤ Fintype.card ι) (i : ι) :
    0 < total w - w i := by
  obtain ⟨j,hj,hne⟩ := Finset.exists_ne_of_one_lt_card
    (s := Finset.univ (α := ι)) (by rw [Finset.card_univ]; exact hc) i
  exact sub_pos.mpr (Finset.single_lt_sum hne (Finset.mem_univ i) hj (hw j)
    (fun k _ _ => (hw k).le))

/-- Counting marginals, including the atom at zero. No bound on the test at zero is needed. -/
theorem counting (hw : ∀ i, 0 < w i) (hc : 2 ≤ Fintype.card ι) (z : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ C) :
    (∫ p, ∑ i, f (p i) ∂padded z w) =
      z * f 0 + ∑ i, ∫ t, f t ∂Beta.law (w i) (total w - w i) := by
  have h : ∀ i : Fin z ⊕ ι, Integrable (fun p => f (p i)) (padded z w) := by
    intro i
    apply (integrable_map_measure hf.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp
    cases i with
    | inl j =>
      rw [padded_zero hw j]
      exact integrable_dirac
    | inr j =>
      rw [padded_marginal hw hc z j]
      exact Beta.bounded_integrable (hw j) (remainder_pos hw hc j) hf hC
  rw [integral_finset_sum _ (fun i _ => h i), Fintype.sum_sum_type]
  congr 1
  · have e : ∀ j : Fin z, (∫ p, f (p (Sum.inl j)) ∂padded z w) = f 0 := by
      intro j
      rw [← integral_map (measurable_pi_apply (Sum.inl j)).aemeasurable
        hf.aestronglyMeasurable, padded_zero hw j, integral_dirac]
    simp [e]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← integral_map (measurable_pi_apply (Sum.inr i)).aemeasurable
      hf.aestronglyMeasurable, padded_marginal hw hc z i]

end Padding

section TwoSizes

variable {d k r z m : ℕ} {α : ℝ}

/-- The first k groups have m extra entries; the remaining r are singletons. -/
def extras (k r m : ℕ) : Fin k ⊕ Fin r → ℕ := Sum.elim (fun _ => m) (fun _ => 0)

def shapes (k r m : ℕ) (α : ℝ) : Fin k ⊕ Fin r → ℝ :=
  Sum.elim (fun _ => α + m * α) (fun _ => α)

theorem shapes_pos (hα : 0 < α) (i : Fin k ⊕ Fin r) : 0 < shapes k r m α i := by
  cases i with
  | inl _ => exact add_pos_of_pos_of_nonneg hα (mul_nonneg (Nat.cast_nonneg m) hα.le)
  | inr _ => exact hα

theorem shapes_total (h : k * (m+1) + r = d + m) :
    total (shapes k r m α) = d * α + m * α := by
  rw [total, Fintype.sum_sum_type]
  simp [shapes]
  have e : (k : ℝ) * (m+1) + r = d + m := by exact_mod_cast h
  calc
    _ = ((k : ℝ) * (m+1) + r) * α := by ring
    _ = _ := by rw [e]; ring

/-- Realize the two-size construction directly from d+m independent input variables. -/
theorem sample (hα : 0 < α) (h : k * (m+1) + r = d + m) (z : ℕ) :
    ∃ e : (Σ i, Fin (extras k r m i + 1)) ≃ Fin (d+m),
      MeasurePreserving (fun x => pad z (normalize (group e x)))
        (independent (fun _ : Fin (d+m) => α)) (padded z (shapes k r m α)) := by
  have hc : Fintype.card (Σ i, Fin (extras k r m i + 1)) = Fintype.card (Fin (d+m)) := by
    rw [Fintype.card_sigma, Fintype.sum_sum_type]
    simp [extras, h]
  let e := Fintype.equivOfCardEq hc
  have hg := grouped (w := fun _ : Fin (d+m) => α) (fun _ => hα) e
  have eq : group e (fun _ => α) = shapes k r m α := by
    funext i
    cases i <;> simp [group, shapes, extras]
    ring
  refine ⟨e, ((measurable_pad z).comp (measurable_normalize.comp hg.measurable)), ?_⟩
  change Measure.map (pad z ∘ (normalize ∘ group e)) _ = _
  rw [← Measure.map_map (measurable_pad z) (measurable_normalize.comp hg.measurable),
    ← Measure.map_map measurable_normalize hg.measurable, hg.map_eq, eq]
  rfl

theorem two_sizes (hα : 0 < α) (h : k * (m+1) + r = d + m) (hc : 2 ≤ k+r) (z : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ C) :
    (∫ p, ∑ i, f (p i) ∂padded z (shapes k r m α)) =
      z * f 0 + (k * (∫ t, f t ∂Beta.law (α + m*α) ((d-1 : ℝ)*α)) +
        r * (∫ t, f t ∂Beta.law α ((d-1 : ℝ)*α + m*α))) := by
  rw [counting (shapes_pos hα) (by simpa using hc) z hf hC, Fintype.sum_sum_type,
    shapes_total h]
  have e : (d : ℝ) * α + m * α - (α + m * α) = (d-1 : ℝ) * α := by ring
  have e' : (d : ℝ) * α + m * α - α = (d-1 : ℝ) * α + m * α := by ring
  simp [shapes, e, e']

/-- If m times the input shape is one, the nonzero marginal is an affine tilt. -/
theorem affine (hα : 0 < α) (h : k * (m+1) + r = d + m) (hc : 2 ≤ k+r) (z : ℕ)
    (hd : 1 < (d : ℝ)) (hm : m * α = 1)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ C) :
    (∫ p, ∑ i, f (p i) ∂padded z (shapes k r m α)) =
      z * f 0 + ∫ t, d * (k*t + (r : ℝ)/(d-1 : ℝ)*(1-t)) * f t ∂Beta.base d α := by
  rw [two_sizes hα h hc z hf hC, hm, Beta.grouped_marginal hd hα _ _ hf hC]

end TwoSizes

section Blocks

open MeasurableSpace

variable {κ : Type*} [Fintype κ] {m : κ → ℕ}

private theorem unzip {X Y : κ → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] (μ : (i : κ) → Measure (X i)) (ν : (i : κ) → Measure (Y i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (fun x : (i : κ) → X i × Y i => (fun i => (x i).1, fun i => (x i).2))
      (Measure.pi fun i => (μ i).prod (ν i)) ((Measure.pi μ).prod (Measure.pi ν)) := by
  have hm : Measurable (fun x : (i : κ) → X i × Y i =>
      (fun i => (x i).1, fun i => (x i).2)) :=
    (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst).prodMk
      (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd)
  refine ⟨hm, Eq.symm (Measure.prod_eq_generateFrom ?_ ?_ ?_ ?_
    (Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn) ?_)⟩
  · exact generateFrom_eq_pi (fun _ => generateFrom_measurableSet)
      (fun i => (μ i).toFiniteSpanningSetsIn.isCountablySpanning)
  · exact generateFrom_eq_pi (fun _ => generateFrom_measurableSet)
      (fun i => (ν i).toFiniteSpanningSetsIn.isCountablySpanning)
  · exact IsPiSystem.pi fun _ => isPiSystem_measurableSet
  · exact IsPiSystem.pi fun _ => isPiSystem_measurableSet
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [mem_univ_pi] at hs ht
    rw [Measure.map_apply hm ((MeasurableSet.univ_pi hs).prod (MeasurableSet.univ_pi ht))]
    have e : (fun x : (i : κ) → X i × Y i => (fun i => (x i).1, fun i => (x i).2)) ⁻¹'
        (univ.pi s ×ˢ univ.pi t) = univ.pi (fun i => s i ×ˢ t i) := by
      ext x
      simp only [mem_preimage, mem_prod, mem_univ_pi, forall_and]
    rw [e, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => Measure.prod_prod _ _

/-- Joint sample space for the internal proportions of each block. -/
abbrev Inside (m : κ → ℕ) := (i : κ) → Fin (m i + 1) → ℝ

def blockTotals (x : Inside m) (i : κ) := total (x i)

def blockLaws (a : Inside m) : Measure (Inside m) := Measure.pi fun i => law (a i)

def blockInputs (a : Inside m) : Measure (Inside m) := Measure.pi fun i => independent (a i)

/-- All internal lists are jointly independent of all block sums. -/
theorem block_joint {a : Inside m} (ha : ∀ i j, 0 < a i j) :
    MeasurePreserving (fun x : Inside m => (blockTotals x, fun i => normalize (x i)))
      (blockInputs a) ((independent (blockTotals a)).prod (blockLaws a)) := by
  haveI : ∀ i, IsProbabilityMeasure (GammaRatio.law (total (a i))) :=
    fun i => GammaRatio.probability (total_pos (ha i))
  haveI : ∀ i, IsProbabilityMeasure (law (a i)) := fun i => probability (ha i)
  have h := measurePreserving_pi (fun i => independent (a i))
    (fun i => (GammaRatio.law (total (a i))).prod (law (a i)))
    (f := fun _ x => (total x, normalize x)) (fun i => joint (ha i))
  exact (unzip (fun i => GammaRatio.law (total (a i))) (fun i => law (a i))).comp h

end Blocks


section Gaussian

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι]

section Input
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]
  (b : OrthonormalBasis ι 𝕜 E)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem gaussian_ne_zero [Nonempty ι] : ∀ᵐ x ∂GammaRatio.vector μ b, x ≠ 0 := by
  have h := GammaRatio.vector_squares μ b
  have hp := positive (a := fun _ : ι => GammaRatio.shape 𝕜)
    (fun _ => GammaRatio.shape_pos)
  filter_upwards [h.quasiMeasurePreserving.ae hp] with x hx
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro he
  subst x
  simpa using hx i

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem gaussian_proportions :
    MeasurePreserving (fun x : E => fun i => ‖@inner 𝕜 E _ (b i) x‖ ^ 2 / ‖x‖ ^ 2)
      (GammaRatio.vector μ b) (law (fun _ : ι => GammaRatio.shape 𝕜)) := by
  have h := GammaRatio.vector_squares μ b
  have k : MeasurePreserving normalize (independent (fun _ : ι => GammaRatio.shape 𝕜))
      (law (fun _ : ι => GammaRatio.shape 𝕜)) := ⟨measurable_normalize, rfl⟩
  have e : (fun x : E => fun i => ‖@inner 𝕜 E _ (b i) x‖ ^ 2 / ‖x‖ ^ 2) =
      normalize ∘ (fun x : E => fun i => ‖@inner 𝕜 E _ (b i) x‖ ^ 2) := by
    funext x i
    simp only [Function.comp_apply, normalize, total, b.sum_sq_norm_inner]
  rw [e]
  exact k.comp h

theorem gaussian_direction [Nonempty ι] {a : E} (ha : ‖a‖ = 1) :
    (GammaRatio.vector μ b).map (Haar.direction 𝕜) = Haar.sphere 𝕜 a := by
  haveI := GammaRatio.vector_probability μ b
  exact Haar.direction_law ha (gaussian_ne_zero μ b) (GammaRatio.invariant μ b)

end Input

/-- The squared moduli of all coordinates of a uniform direction, jointly. -/
theorem sphere_squares [Nonempty ι] (b : OrthonormalBasis ι 𝕜 E) {a : E} (ha : ‖a‖ = 1) :
    MeasurePreserving (fun x => fun i => Haar.height 𝕜 (b i) x) (Haar.sphere 𝕜 a)
      (law (fun _ : ι => GammaRatio.shape 𝕜)) := by
  letI := borel 𝕜
  letI : BorelSpace 𝕜 := ⟨rfl⟩
  let μ : Measure 𝕜 := Measure.addHaar
  haveI : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  have hm : Measurable (fun x => fun i => Haar.height 𝕜 (b i) x) :=
    measurable_pi_lambda _ fun i => (Haar.height_cont _).measurable
  refine ⟨hm, ?_⟩
  rw [← gaussian_direction μ b ha, Measure.map_map hm Haar.direction_measurable]
  refine Eq.trans (Measure.map_congr ?_) (gaussian_proportions μ b).map_eq
  filter_upwards with x
  funext i
  simp [Function.comp, Haar.height, Haar.direction, inner_smul_right,
    norm_mul, mul_pow, div_eq_mul_inv, mul_comm]

theorem sphere_marginal (b : OrthonormalBasis ι 𝕜 E) {a : E} (ha : ‖a‖ = 1)
    (hc : 2 ≤ Fintype.card ι) (i : ι) :
    (Haar.sphere 𝕜 a).map (Haar.height 𝕜 (b i)) =
      Beta.base (Fintype.card ι) (GammaRatio.shape 𝕜) := by
  haveI : Nonempty ι := ⟨i⟩
  have h := sphere_squares b ha
  have k := marginal_of_card (w := fun _ : ι => GammaRatio.shape 𝕜)
    (fun _ => GammaRatio.shape_pos) hc i
  rw [← h.map_eq, Measure.map_map (measurable_pi_apply _) h.measurable] at k
  simpa only [Function.comp_def, total, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Beta.base, sub_mul, one_mul] using k

end Gaussian


section Axes

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]

/-- A unit axis whose Haar height has the prescribed beta law. -/
theorem axis {n : ℕ} (hd : 2 ≤ Module.finrank 𝕜 E)
    (hn : GammaRatio.shape 𝕜 = 1 / (n : ℝ)) :
    letI := borel E
    letI : BorelSpace E := ⟨rfl⟩
    ∃ a : E, ‖a‖ = 1 ∧ (Haar.sphere 𝕜 a).map (Haar.height 𝕜 a) =
      Beta.base (Module.finrank 𝕜 E) (1 / (n : ℝ)) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let b := stdOrthonormalBasis 𝕜 E
  let i : Fin (Module.finrank 𝕜 E) := ⟨0, by omega⟩
  refine ⟨b i, b.norm_eq_one i, ?_⟩
  have h := sphere_marginal b (b.norm_eq_one i) (by simpa using hd) i
  rw [Fintype.card_fin, hn] at h
  exact h

theorem real_shape : GammaRatio.shape ℝ = 1 / ((2 : ℕ) : ℝ) := by
  norm_num [GammaRatio.shape]

theorem complex_shape : GammaRatio.shape ℂ = 1 / ((1 : ℕ) : ℝ) := by
  norm_num [GammaRatio.shape, Module.finrank_eq_card_basis Complex.basisOneI]

variable {d n : ℕ}
local notation "V" => EuclideanSpace 𝕜 (Fin d)

/-- Invariant input on coordinate space, before radial normalization. -/
theorem gaussian_coordinates [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ d) (hn : GammaRatio.shape 𝕜 = 1 / (n : ℝ)) (i : Fin d) :
    ∃ m : Measure V, IsProbabilityMeasure m ∧ (∀ᵐ y ∂m, y ≠ 0) ∧
      (∀ e : V ≃ₗᵢ[𝕜] V, m.map e = m) ∧
      m.map (fun y => ‖y i‖ ^ 2 / ‖y‖ ^ 2) = Beta.base d (1 / (n : ℝ)) := by
  letI := borel 𝕜
  letI : BorelSpace 𝕜 := ⟨rfl⟩
  let μ : Measure 𝕜 := Measure.addHaar
  haveI : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  haveI : Nonempty (Fin d) := ⟨i⟩
  let b := EuclideanSpace.basisFun (Fin d) 𝕜
  refine ⟨GammaRatio.vector μ b, GammaRatio.vector_probability μ b, gaussian_ne_zero μ b,
    GammaRatio.invariant μ b, ?_⟩
  have h := gaussian_proportions μ b
  have k := marginal_of_card (w := fun _ : Fin d => GammaRatio.shape 𝕜)
    (fun _ => GammaRatio.shape_pos) (by simpa using hd) i
  rw [← h.map_eq, Measure.map_map (measurable_pi_apply _) h.measurable] at k
  have he (x : V) : @inner 𝕜 V _ (b i) x = x i := (b.repr_apply_apply x i).symm
  simpa only [Function.comp_def, he, total, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Beta.base, sub_mul, one_mul, hn] using k

end Axes

end ProjectiveMomentLifting.Dirichlet
