import ProjectiveMomentLifting.Simultaneous
import ProjectiveMomentLifting.RealAnchorProjection

/-! The plan supplies a three-column index only. The latitude law on
the real sphere uses shape one half, independently of that index. -/
noncomputable section
namespace ProjectiveMomentLifting.LowSelection
open MeasureTheory Borel Kernels Grouped OrbitLaw Haar ProjectiveModel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (c : Chart ℝ E)
local notation "X" => Rays c
local notation "Y" => ProjectiveModel.Frames ℝ E 3

def index : Plan := ⟨3,1,Or.inr ⟨rfl,le_rfl⟩⟩

def frameSum : F X →ₗ[ℝ] F Y :=
  sumMap (ray (p := index) c) (ray_meas c)

def coordinates := feature (p := index) b c

def kernel (q : ListLaws.Law 3) := mixed (p := index) b c q

instance kernel_prob (q : ListLaws.Law 3) : ProbabilityTheory.IsMarkovKernel (kernel b c q) := by
  unfold kernel
  infer_instance

theorem evaluation (q : ListLaws.Law 3) (f : F X) (x : X) :
    value (operator (kernel b c q) (frameSum c f)) x =
      ∫ t, ∑ i, mean c f x (t i) ∂q.μ := by
  rw [operator_apply]
  refine Eq.trans ?_ (mixture_sum (p := index) b c f x q)
  apply integral_congr_ae
  filter_upwards with y
  exact sumMap_eval (ray (p := index) c) (ray_meas c) f y

def axial : ListLaws.Law 3 := ListLaws.first 0

def equatorial (f : F X) : F X :=
  (1/2:ℝ) • (operator (kernel b c axial) (frameSum c f) - f)

theorem equatorial_eval (f : F X) (x : X) :
    value (equatorial b c f) x = mean c f x 0 := by
  change 1/2 * (value (operator (kernel b c axial) (frameSum c f)) x - value f x) = _
  rw [evaluation,axial,ListLaws.first_mean,(statistics c f x).2.2]
  push_cast
  ring

theorem fixed_sum (f : F X) :
    operator (kernel b c axial) (frameSum c f) = f + (2:ℝ) • equatorial b c f := by
  unfold equatorial
  module

theorem real_moments (f : F X) (x : X) :
    (∫ t, mean c f x t ∂Beta.base 3 (1/2)) = (∫ y, value f y ∂isotropic c) ∧
    (∫ t, t * mean c f x t ∂Beta.base 3 (1/2)) =
      value (weighted (isotropic c) (coordinates b c) f) x := by
  have hd : Module.finrank ℝ E = 3 := by simpa using Module.finrank_eq_card_basis b.toBasis
  have aux (u : ℝ → ℝ) := latitude_disintegration (b := u) (n := 2)
    (by omega : 2 ≤ Module.finrank ℝ E) Dirichlet.real_shape c.ha c.hw c.ho (unit c x)
    ((measurable_value f).comp (proj_meas c)) (phase c f) (fun _ => value_bound f _)
  rw [hd] at aux
  simp only [Nat.cast_ofNat] at aux
  constructor
  · rw [isotropic,integral_map (proj_meas c).aemeasurable
      (measurable_value f).aestronglyMeasurable]
    simpa only [one_mul,mean,Function.comp_apply] using
      aux (fun _ => 1) (measurable_const (a := (1:ℝ))) (B := 1) (by simp)
  · have hi : Measurable (fun y => overlap (coordinates b c) x y * value f y) :=
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul
        (measurable_value (coordinates b c i)))).mul (measurable_value _)
    rw [weighted_eval,isotropic,integral_map (proj_meas c).aemeasurable hi.aestronglyMeasurable]
    refine (aux id measurable_id (B := 1) (fun t ht => ?_)).trans ?_
    · rw [id_eq,abs_of_nonneg ht.1]; exact ht.2
    · apply integral_congr_ae
      filter_upwards [Haar.support (𝕜 := ℝ) c.ha] with y hy
      rw [coordinates,overlap_height]
      exact congrArg (· * value f (project c y)) (section_height c.hs x.val hy).symm

end ProjectiveMomentLifting.LowSelection
