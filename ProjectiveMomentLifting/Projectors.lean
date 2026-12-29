import ProjectiveMomentLifting.Concrete
import ProjectiveMomentLifting.Prices

/-! The columns of each rank-one orthogonal projection represent its
ray without a phase choice. The marginal equation is an identity
of finite measures on this matrix space. -/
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

def proj (x : U) : Z := fun i => ip (vec x) (b i) • vec x

def normalized (x : E) : Z := fun i => ((‖x‖:𝕜)^2)⁻¹ • (ip x (b i) • x)

omit [FiniteDimensional 𝕜 E] in
theorem normalized_unit (x : U) : normalized b (vec x) = proj b x := by
  funext i
  simp [normalized,norm_vec,proj]

omit [FiniteDimensional 𝕜 E] in
theorem normalized_smul (x : E) (a : 𝕜) (ha : a ≠ 0) :
    normalized b (a • x) = normalized b x := by
  funext i
  simp only [normalized,inner_smul_left,norm_smul,RCLike.ofReal_mul,mul_pow,
    smul_smul]
  congr 1
  have hn : (‖a‖:𝕜) ≠ 0 := by simp [ha]
  rw [mul_right_comm (conj a),RCLike.conj_mul]
  field_simp
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hn)

theorem normalized_ray (x : E) (hx : x ≠ 0) :
    normalized b x = proj b (Families.ray b x) := by
  rw [← normalized_unit,← normalized_smul b (vec (Families.ray b x)) (‖x‖:𝕜)
    (by simp [hx]), Families.reconstruct]

omit [FiniteDimensional 𝕜 E] in
theorem proj_cont : Continuous (proj b) :=
  continuous_pi fun _ => (vec_cont.inner continuous_const).smul vec_cont

def frame (i : Fin p.d) (g : A) := proj b (col b i g)

theorem frame_cont (i : Fin p.d) : Continuous (frame b i) :=
  (proj_cont b).comp (col_cont b i)

variable [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
theorem normalized_meas : Measurable (normalized b) := by
  letI := FiniteDimensional.proper 𝕜 E
  letI := borel 𝕜
  letI : BorelSpace 𝕜 := ⟨rfl⟩
  refine measurable_pi_lambda _ fun i => ?_
  have hm : Measurable (fun x : E => ((‖x‖:𝕜)^2)⁻¹) :=
    ((RCLike.continuous_ofReal.comp continuous_norm).pow 2).measurable.inv
  exact hm.smul ((continuous_id.inner continuous_const).smul continuous_id).measurable

theorem reader {f : E → ℝ} (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    (hs : ∀ x (a : 𝕜), a ≠ 0 → f (a • x) = f x) :
    ∃ r : Z → ℝ, Measurable r ∧ (∀ z, |r z| ≤ M) ∧ ∀ x, r (proj b x) = f (vec x) := by
  classical
  letI : Nonempty (Fin p.d) := ⟨⟨0,hd p⟩⟩
  let t := fun (z : Z) i => if z i = 0 then -M else f (z i)
  have h (i) : Measurable (fun z => t z i) :=
    Measurable.ite ((measurable_pi_apply i) (measurableSet_singleton _))
      measurable_const (hm.comp (measurable_pi_apply i))
  have ht (z : Z) (i) : |t z i| ≤ M := by
    unfold t; split
    · rw [abs_neg,abs_of_nonneg ((abs_nonneg _).trans (hb 0))]
    · exact hb _
  have hu (z : Z) : BddAbove (Set.range (t z)) := Set.finite_range _ |>.bddAbove
  refine ⟨fun z => ⨆ i, t z i,Measurable.iSup h,fun z => abs_le.mpr ⟨?_,?_⟩,fun x => ?_⟩
  · let i : Fin p.d := ⟨0,hd p⟩
    exact (abs_le.mp (ht z i)).1.trans (le_ciSup (hu z) i)
  · exact ciSup_le fun i => (abs_le.mp (ht z i)).2
  · have hn : vec x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_vec];norm_num)
    have hx : ∃ i, ip (vec x) (b i) ≠ 0 := by
      by_contra! he
      have hv := b.sum_inner_mul_inner (vec x) (vec x)
      simp [he,inner_self_eq_norm_sq_to_K,norm_vec] at hv
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · unfold t
      split
      · exact (abs_le.mp (hb _)).1
      · rename_i hi
        exact (hs _ _ (fun h0 => hi (by simp [proj,h0]))).le
    · obtain ⟨i,hi⟩ := hx
      refine le_trans ?_ (le_ciSup (hu _) i)
      unfold t
      rw [if_neg (show proj b x i ≠ 0 from smul_ne_zero hi hn)]
      exact (hs _ _ hi).symm.le

def law (a : Iso p.d (feature b)) : Measure Z := a.law.map (proj b)

instance law_prob (a : Iso p.d (feature b)) : IsProbabilityMeasure (law b a) := by
  letI := FiniteDimensional.proper 𝕜 E
  exact isProbabilityMeasure_map (proj_cont b).measurable.aemeasurable

theorem law_eval (a : Iso p.d (feature b)) {f : Z → ℝ} (hm : Measurable f) :
    (∫ z, f z ∂law b a) = ∫ x, f (proj b x) ∂a.law := by
  letI := FiniteDimensional.proper 𝕜 E
  exact integral_map (proj_cont b).measurable.aemeasurable hm.aestronglyMeasurable

theorem base_eval (u : A) {f : Z → ℝ} (hm : Measurable f) :
    p.d * (∫ z, f z ∂law b (base (columns b) u)) = Prices.values (frame b) f u := by
  letI := FiniteDimensional.proper 𝕜 E
  rw [law_eval b _ hm]
  exact empirical_eval (hd p) (fun i => col b i u) (hm.comp (proj_cont b).measurable)

def budget (u : A) (a : Iso p.d (feature b)) (C : ℝ) :=
  Prices.Lifts (frame b) (law b a) (law b (base (columns b) u)) C

def price (u : A) (a : Iso p.d (feature b)) :=
  Prices.cost (frame b) (law b a) (law b (base (columns b) u))

def cIso (u : A) := ⨆ a, price b u a

end ProjectiveMomentLifting.Anchor
