import ProjectiveMomentLifting.MovingMask
import ProjectiveMomentLifting.MovingCenter
import ProjectiveMomentLifting.MovingVary
noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel ProjectiveModel Grouped Haar Filter Topology Radial
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d
local notation "Q" => Kernels.momentSpace (feature b c)
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 220000

namespace Grid
variable {b c} {n : ℕ} {ψ : ℝ → ℝ} {u a T r m ε B M : ℝ}
    (g : Grid b c n ψ u T m ε) (h : Params p.d ψ u a T r)


open Classical in
private theorem few {Z : Type*} {d : ℕ} (s : ℕ → Set Z) (y : Z)
    (A : Finset ℕ) (ha : A.card ≤ d) (hs : ∀ i, y ∈ s i → i ∈ A)
    (t : Finset ℕ) : (t.filter (fun i => y ∈ s i)).card ≤ d :=
  (Finset.card_le_card fun i hi => hs i (Finset.mem_filter.mp hi).2).trans ha

def packet (x : X) : Packet Q Y where
  z := needle b c x
  L := g.L x
  Lm i := g.L (needle b c x i)
  near := g.near x
  valid i := g.annihilate _
  s i := Params.masked c (needle b c x i)
  hs i := Params.measurable_mask c _
  cap := p.d*p.d
  sparse s y := by
    obtain ⟨A,ha,hs⟩ := needle_hits b c x y
    exact few (fun i => Params.masked c (needle b c x i)) y A ha hs s
  spike i := h.sing c (needle b c x i)
  bound i := h.sing_bound b c _
  support i y hy := by
    rw [h.sing_eval]
    exact Set.indicator_of_not_mem hy _



include g h in
theorem boundR (R : lawspace Q →ₗ[ℝ] Dual (F Y)) (hb : 0 ≤ B) (hr : ∀ σ : lawspace Q, ‖R σ‖ ≤ B*‖σ.val‖)
    (he : ε ≤ 1) (x : X) (i : ℕ) :
    ‖R ((g.packet h x).input i)‖ ≤ B*(T+1) := by
  apply (hr _).trans
  apply mul_le_mul_of_nonneg_left _ hb
  let z := needle b c x i
  change ‖(atom z).val-g.L z‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add (atom_bound _) (g.L_norm z)).trans (by linarith))

include g h in
theorem lower_input (x : X) (hx : ∀ j, H x (g.x j) ≠ 0 ∧ H x (g.x j) ≠ 1) :
    T*threshold p.d + r + a*(-1-m)-ε ≤ T*(value (h.probe c x) x - g.L x (h.probe c x)) := by
  let v := ∑ i, g.coeff x i * ψ (H x (g.x i))
  have he : T*g.L x (h.probe c x) = a*(v-u) := by
    rw [g.at_test,Finset.mul_sum]
    calc
      _ = ∑ i, (a*(g.coeff x i * ψ (H x (g.x i)))-a*u*g.coeff x i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_left_comm,h.prices c _ _ (hx i).1 (hx i).2]
        ring
      _ = _ := by
        unfold v
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
          show ∑ i, g.coeff x i = 1 from g.exactOne x]
        ring
  rw [mul_sub T,h.first,he]
  have hv : |v-m| ≤ ε := g.diagonal x
  have hh : |a*(v-m)| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.small).trans hv
  linarith only [(abs_le.mp hh).2]

include g h in
theorem lower (R : lawspace Q →ₗ[ℝ] Dual (F Y)) (hs : ∀ (σ : lawspace Q) (f : F X), R σ (score (p := p) c f) = σ.val f)
    (x : X) (hm : ∀ i, ‖R ((g.packet h x).input i)‖ ≤ M) :
    T*threshold p.d + r + a*(-1-m)-ε ≤
      T*(g.packet h x).cost R+(g.packet h x).part R hm (h.raw c x (p.d*u)) := by
  apply ge_of_tendsto ((g.packet h x).vary R hm _ _ (h.raw_lim b c x (p.d*u)) T)
  have he : ∀ᶠ i in along, ∀ j, H (needle b c x i) (g.x j) ≠ 0 ∧
      H (needle b c x i) (g.x j) ≠ 1 :=
    eventually_all.mpr fun j => (needle_avoid b c x (g.x j)).filter_mono along_le
  filter_upwards [he] with i hi
  let z := needle b c x i
  change _ ≤ R ((g.packet h x).input i)
    (T • h.sing c z + off (Params.masked c z) (Params.measurable_mask c z)
      (h.raw c z (p.d*u)))
  rw [h.identity_test b c,map_smul,smul_eq_mul,hs]
  exact g.lower_input h z hi

end Grid

end ProjectiveMomentLifting.Moving
