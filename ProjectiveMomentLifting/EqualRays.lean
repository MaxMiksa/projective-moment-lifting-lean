import ProjectiveMomentLifting.EqualBlocks
import ProjectiveMomentLifting.Projectors

noncomputable section
namespace ProjectiveMomentLifting.Equal
open Coordinates Anchor Grouped
open Set Filter Topology
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "U" => Coordinates.Unit E
local notation "Z" => (Fin p.d → E)

local notation "ip" => @inner 𝕜 E _

def centered (x : U) : Z := proj b x - (p.d : ℝ)⁻¹ • (fun i => b i)

omit [FiniteDimensional 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
theorem continuous_centered : Continuous (centered b) :=
  (proj_cont b).sub continuous_const

theorem dimBound (p : Plan) : 3 ≤ p.d := by
  rcases p.valid with h|h <;> omega

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
include b in
theorem extend (x : U) : ∃ (c : OrthonormalBasis (Fin p.d) 𝕜 E) (i : Fin p.d),
    c i = vec x := by
  let i : Fin p.d := ⟨0, by have := dimBound p; omega⟩
  have h := (b.norm_eq_one i).trans (norm_vec x).symm
  exact ⟨b.map (unitary.linearIsometryEquiv (Haar.rotation 𝕜 h)), i,
    Haar.rotation_self (𝕜 := 𝕜) h⟩

def evaluate (v : E) (z : Z) : E := ∑ i, b.repr v i • z i

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem evaluate_proj (v : E) (x : U) :
    evaluate b v (proj b x) = ip (vec x) v • vec x := by
  unfold evaluate proj
  simp_rw [OrthonormalBasis.repr_apply_apply, smul_smul, mul_comm (ip (b _) v)]
  rw [← Finset.sum_smul, b.sum_inner_mul_inner]

def level (v : E) (z : Z) := ‖evaluate b v z‖ ^ 2

omit [FiniteDimensional 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem level_proj (v : E) (x : U) : level b v (proj b x) = Haar.height 𝕜 v (vec x) := by
  rw [level, evaluate_proj, norm_smul, norm_vec, mul_one, Haar.height, norm_inner_symm]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
include b in
theorem fresh (x : U) (s : Finset Z) (V : Set U) (hv : V ∈ 𝓝 x) :
    ∃ y ∈ V, proj b y ∉ s := by
  classical
  obtain ⟨c,i,hi⟩ := extend b x
  haveI : Nontrivial (Fin p.d) := Fin.nontrivial_iff_two_le.mpr (by have := dimBound p; omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have ho : ip (vec x) (c j) = 0 := hi ▸ c.inner_eq_zero hj.symm
  change V ∈ 𝓝 (show {v : E // ‖v‖ = 1} from x) at hv
  rw [nhds_subtype] at hv
  obtain ⟨W,hW,hsub⟩ := mem_comap.mp hv
  have ht : Tendsto (Haar.meridian 𝕜 (vec x) (c j)) (𝓝[<] 1) (𝓝 (vec x)) := by
    have h := (Haar.meridian_cont (𝕜 := 𝕜) (vec x) (c j)).continuousAt
      (x := (1 : ℝ)) |>.continuousWithinAt (s := Iio 1)
    simpa [ContinuousWithinAt, Haar.meridian] using h
  have hgood : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Icc (0:ℝ) 1 ∧
      Haar.meridian 𝕜 (vec x) (c j) t ∈ W ∧ t ∉ s.image (level b (vec x)) := by
    filter_upwards [ht hW, avoid (s.image (level b (vec x))), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t hw ha hl hr
    exact ⟨⟨le_of_lt hr, le_of_lt hl⟩,hw,ha⟩
  obtain ⟨t,ht',hw,ha⟩ := hgood.exists
  obtain ⟨hu,he⟩ := Haar.meridian_spec (norm_vec x) (c.norm_eq_one j) ho ht'
  let y : U := ⟨_,hu⟩
  refine ⟨y, hsub (show y ∈ _ from hw), fun hy => ha ?_⟩
  exact Finset.mem_image.mpr ⟨_,hy,(level_proj b _ y).trans he⟩

end ProjectiveMomentLifting.Equal
