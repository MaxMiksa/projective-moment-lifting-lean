import ProjectiveMomentLifting.RadialTests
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

lemma reproduce_features {k : ℕ} {x : Fin k → unitary (E →L[𝕜] E)} {w : Fin k → ℝ}
    (eq : ∀ j, Exact (uniform G) x w (pairs b c j))
    {n : ℕ} (hn : n = 1 ∨ n = 2) (shape : GammaRatio.shape 𝕜 = 1/(n:ℝ)) (y : X) :
    (∑ i, w i * K p.d n (H y (node c (x i)))) = 1 ∧
    (∀ j, (∑ i, w i * K p.d n (H y (node c (x i))) * value (feature b c j) (node c (x i))) =
        value (feature b c j) y) := by
  constructor
  · have e := sampled b c eq n y y 0 1
    simp only [Exact,zero_mul,zero_add,mul_one] at e
    simp_rw [node_h]
    exact e.trans ((marginal b c shape (unit c y) (K_cont p.d n)).trans (moments p hn).1)
  let v (z : X) (j : Coordinates.Index p) := value (feature b c j) z
  let q i := w i*K p.d n (H y (node c (x i)))
  have h (z : X) :
      ∑ i, q i*(∑ j, v z j*v (node c (x i)) j) = ∑ j, v y j*v z j := by
    change ∑ i, q i*Kernels.overlap (feature b c) z (node c (x i)) =
      Kernels.overlap (feature b c) y z
    have e := sampled b c eq n y z 1 0
    simp only [Exact,one_mul,add_zero] at e
    simp only [q,overlap_height,mul_assoc]
    have ht (a : X) (u : G) : height 𝕜 a.val (node c u).val = h c a.val u := node_h c a u
    simp_rw [ht,node_h]
    exact e.trans (reproduce b c hn shape (unit c y) (unit c z))
  apply separate q (fun i => v (node c (x i))) (v y)
  rintro t (rfl|⟨i,rfl⟩)
  · exact h y
  · exact h _
