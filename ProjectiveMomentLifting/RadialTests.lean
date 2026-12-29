import ProjectiveMomentLifting.RadialReproduce
import ProjectiveMomentLifting.RadialLinear
noncomputable section
namespace ProjectiveMomentLifting.Radial
open MeasureTheory Haar Grouped ProjectiveModel Borel
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
local notation "G" => unitary (E →L[𝕜] E)
local notation "ip" => @inner 𝕜 E _

open Finset
abbrev Index (p : Plan) := Option (Coordinates.Index p)

def node (u : G) := project c (sample c u)
def test (j : Index p) (u : G) : ℝ :=
  match j with
  | none => 1
  | some a => Coordinates.coord b a ⟨sample c u,sample_unit c u⟩

omit [BorelSpace E] in
lemma test_cont (j : Index p) : Continuous (test b c j) := by
  cases j with
  | none => exact continuous_const
  | some a =>
    have h : Continuous (fun u : G => (⟨sample c u,sample_unit c u⟩ : Coordinates.Unit E)) :=
      (sample_cont c).subtype_mk _
    exact (Coordinates.coord_cont b a).comp h

lemma test_node (u : G) (j : Coordinates.Index p) :
    test b c (some j) u = value (feature b c j) (node c u) := by
  change Coordinates.coord b j ⟨sample c u,sample_unit c u⟩ = Coordinates.coord b j (Concrete.restrictUnit b (node c u).val)
  rw [Concrete.on_unit b _ (unit c _)]
  obtain ⟨a,ha,e⟩ := c.hs _ (sample_unit c u)
  have h : (node c u).val = a • sample c u := e
  have l (i k : Fin p.d) :
      Coordinates.entry b i k ⟨(node c u).val,unit c _⟩ =
        Coordinates.entry b i k ⟨sample c u,sample_unit c u⟩ := by
    change ip (b i) (node c u).val * ip (node c u).val (b k) = _
    rw [h,inner_smul_right,inner_smul_left,mul_mul_mul_comm,RCLike.mul_conj,ha]
    simp [Coordinates.entry,Coordinates.vec]
  unfold Coordinates.coord
  rw [l]

omit [FiniteDimensional 𝕜 E] [BorelSpace E] in
lemma node_h (y : X) (u : G) : H y (node c u) = h c y.val u :=
  OrbitLaw.section_height c.hs y.val (sample_unit c u)

omit [FiniteDimensional 𝕜 E] [BorelSpace E] in
lemma frame_h (z : Y) (i : Fin p.d) (u : G) :
    H (node c u) (ray c i z) = h c (z.val i) u := by
  rw [H,height_symm]
  change height 𝕜 (c.r (z.val i)) (c.r (sample c u)) = _
  rw [OrbitLaw.section_height c.hs _ (sample_unit c u),height_symm,
    OrbitLaw.section_height c.hs _ (z.property.1 i),height_symm]
  rfl

def coeff (y : X) (a d : ℝ) : Index p → ℝ
  | none => d
  | some j => a * value (feature b c j) y

lemma expand (y : X) (u : G) (a d : ℝ) :
    ∑ j, coeff b c y a d j * test b c j u = a * h c y.val u + d := by
  rw [Fintype.sum_option,← node_h c y u,H,← overlap_height b c y (node c u)]
  change d*1 + (∑ j, a*value (feature b c j) y*test b c (some j) u) =
    a*(∑ j, value (feature b c j) y*value (feature b c j) (node c u))+d
  simp_rw [test_node,mul_assoc,← mul_sum]
  ring

def pairs (j : Index p × Index p) (u : G) := test b c j.1 u * test b c j.2 u

lemma sampled {k : ℕ} {x : Fin k → unitary (E →L[𝕜] E)} {w : Fin k → ℝ}
    (eq : ∀ j, Exact (uniform G) x w (pairs b c j)) (n : ℕ)
    (y z : X) (a d : ℝ) :
    Exact (uniform G) x w (fun u => K p.d n (h c y.val u)*(a*h c z.val u+d)) := by
  have e := bilinear_exact (test_cont b c) (fun i j => eq (i,j))
    (coeff b c y (p.d*(1+(p.d:ℝ)/n)) (-(p.d:ℝ)*(1/n))) (coeff b c z a d)
  convert e using 1
  funext u
  rw [expand,expand]
  unfold K
  ring
