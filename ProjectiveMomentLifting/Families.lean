import ProjectiveMomentLifting.Coordinates

/-! Parseval families and probability measures give the same test values.
The forward construction allows arbitrary index sets and zero vectors.
The converse discretizes a single continuous test together with all its
moment coordinates. -/

noncomputable section
namespace ProjectiveMomentLifting.Families
open MeasureTheory Borel Measured Realized Kernels Grouped Coordinates
open scoped InnerProductSpace Haar
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}
  (b : OrthonormalBasis (Fin p.d) 𝕜 E)

local notation "X" => Coordinates.Unit E
local notation "ip" => @inner 𝕜 E _

open Classical in
def ray (y : E) : X :=
  if h : y = 0 then (columns b).axis
  else ⟨(‖y‖:𝕜)⁻¹ • y, norm_smul_inv_norm h⟩

theorem reconstruct (y : E) : (‖y‖:𝕜) • vec (ray b y) = y := by
  by_cases h : y = 0
  · simp [h]
  · rw [ray,dif_neg h]
    exact smul_inv_smul₀ (by simp [h] : (‖y‖:𝕜) ≠ 0) y

theorem energy (x : X) (y : E) :
    ‖y‖^2 * overlap (feature b) (ray b y) x = ‖ip y (vec x)‖^2 := by
  rw [overlap_eq,← mul_pow]
  conv_rhs => rw [← reconstruct b y,inner_smul_left,norm_mul,RCLike.norm_conj,
    RCLike.norm_ofReal,abs_norm]

variable {w : ι → E}

def atoms (w : ι → E) (i : ι) : Measure X :=
  ENNReal.ofReal (‖w i‖^2 / p.d) • Measure.dirac (ray b (w i))

theorem probability (hw : Simplex.IsParseval 𝕜 w) :
    IsProbabilityMeasure (Measure.sum (atoms b w)) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [atoms, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have hs := (Simplex.trace 𝕜 hw b).div_const (p.d:ℝ)
  have hp : (p.d:ℝ) ≠ 0 := by exact_mod_cast (hd p).ne'
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable,
    hs.tsum_eq, div_self hp, ENNReal.ofReal_one]

theorem evaluation {g : X → ℝ} (hi : Integrable g (Measure.sum (atoms b w))) :
    HasSum (fun i => ‖w i‖^2 * g (ray b (w i)))
      ((p.d:ℝ) * ∫ x, g x ∂Measure.sum (atoms b w)) := by
  have hp : (p.d:ℝ) ≠ 0 := by exact_mod_cast (hd p).ne'
  have h := (hasSum_integral_measure hi).mul_left (p.d:ℝ)
  convert h using 1
  funext i
  simp only [atoms,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal
    (show 0 ≤ ‖w i‖^2 / (p.d:ℝ) by positivity),smul_eq_mul]
  field_simp

def isotropic_of_frame (hw : Simplex.IsParseval 𝕜 w) : Iso p.d (feature b) where
  law := Measure.sum (atoms b w)
  prob := probability b hw
  moment x := by
    haveI := probability b hw
    have h := evaluation b (overlap_integrable (feature b) x (Measure.sum (atoms b w)))
    simp_rw [energy] at h
    exact (h.unique (hw (vec x))).trans (by rw [norm_vec,one_pow])

theorem frame_linear (o : Orbit p (feature b) (col b))
    (hw : Simplex.IsParseval 𝕜 w) (g : F X) :
    |∑' i, ‖w i‖^2 * value g (ray b (w i))| ≤
      (if p.n = 2 then 3*(p.d:ℝ)+13 else 4*(p.d:ℝ)+9) * ‖sumMap (col b) o.measurable g‖ := by
  haveI := probability b hw
  rw [(evaluation b (integrable_value g (Measure.sum (atoms b w)))).tsum_eq]
  exact o.marginals.parseval_linear (isotropic o (columns b).axis (isotropic_of_frame b hw)) g

theorem discretize (a : Iso p.d (feature b)) {g : X → ℝ} (hg : Continuous g) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (z : Fin n → X), (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) = 1 ∧
      (∀ y, (p.d:ℝ) * ∑ i, w i * overlap (feature b) (z i) y = 1) ∧
      (∑ i, w i * g (z i)) = ∫ x, g x ∂a.law := by
  letI := compact_unit b
  let P := fun x : X => fun j : Index p => value (feature b j) x
  have hc : Continuous P := continuous_pi fun j => coord_cont b j
  obtain ⟨n,w,z,hw,hm,he,ht⟩ := Discretization.joint a.law hc hg
  have hi := hc.integrable_of_hasCompactSupport (μ := a.law) (HasCompactSupport.of_compactSpace _)
  have h (j : Index p) : (∑ i, w i * value (feature b j) (z i)) =
      ∫ x, value (feature b j) x ∂a.law := by
    let L : (Index p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have e := congrArg L he
    rw [map_sum,← L.integral_comp_comm hi] at e
    exact e
  refine ⟨n,w,z,hw,hm,fun y => ?_,ht⟩
  conv_rhs => rw [← a.moment y]
  congr 1
  simp_rw [overlap, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm,integral_finset_sum _ (fun j _ =>
    (integrable_value (feature b j) a.law).mul_const (value (feature b j) y))]
  simp_rw [← Finset.sum_mul,h,integral_mul_const]


def scaled (r : ℝ) (x : X) : E := (Real.sqrt r : 𝕜) • vec x

theorem scaled_norm {r : ℝ} (hr : 0 ≤ r) (x : X) :
    ‖scaled (𝕜 := 𝕜) r x‖^2 = r := by
  simp [scaled,norm_smul,RCLike.norm_ofReal,norm_vec,Real.sq_sqrt hr]

theorem scaled_value {r : ℝ} (hr : 0 ≤ r) (x : X) (g : X → ℝ) :
    ‖scaled (𝕜 := 𝕜) r x‖^2 * g (ray b (scaled (𝕜 := 𝕜) r x)) = r * g x := by
  rw [scaled_norm hr]
  rcases hr.eq_or_lt with h|h
  · simp [← h]
  congr 2
  apply Subtype.ext
  have he := reconstruct b (scaled (𝕜 := 𝕜) r x)
  unfold scaled at he
  rw [norm_smul,RCLike.norm_ofReal,norm_vec,mul_one,abs_of_nonneg (Real.sqrt_nonneg _)] at he
  exact smul_right_injective _ (show (Real.sqrt r : 𝕜) ≠ 0 by
    simp [(Real.sqrt_pos.mpr h).ne']) he

theorem finite_frame (a : Iso p.d (feature b)) {g : X → ℝ} (hg : Continuous g) :
    ∃ (n : ℕ) (v : Fin n → E), Simplex.IsParseval 𝕜 v ∧
      (∑ i, ‖v i‖^2 * g (ray b (v i))) = (p.d:ℝ) * ∫ x, g x ∂a.law := by
  obtain ⟨n,w,z,hw,_,hm,he⟩ := discretize b a hg
  let v := fun i => scaled (𝕜 := 𝕜) (p.d * w i) (z i)
  have hv (f : X → ℝ) : (∑ i, ‖v i‖^2 * f (ray b (v i))) =
      (p.d:ℝ) * ∑ i, w i * f (z i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc]
    exact scaled_value b (mul_nonneg (Nat.cast_nonneg _) (hw i)) _ _
  refine ⟨n,v,?_,(hv g).trans (congrArg ((p.d:ℝ) * ·) he)⟩
  intro y
  have ht := (hv (fun x => overlap (feature b) x (ray b y))).trans (hm (ray b y))
  simp_rw [energy] at ht
  suffices (∑ i, ‖ip (v i) y‖^2) = ‖y‖^2 by
    rw [← this]
    exact hasSum_fintype _
  calc
    _ = ‖y‖^2 * ∑ i, ‖ip (v i) (vec (ray b y))‖^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← reconstruct b y,inner_smul_right,norm_mul,RCLike.norm_ofReal,
        abs_norm,mul_pow]
    _ = _ := by rw [ht,mul_one]

end ProjectiveMomentLifting.Families
