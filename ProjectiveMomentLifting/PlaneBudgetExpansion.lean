import ProjectiveMomentLifting.PlaneBudgetHaar
import ProjectiveMomentLifting.PlaneBudgetPairing

/-! Reduction to the one-column fourth moment and three latitude integrals. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneBudget
open MeasureTheory Haar PlaneMoments HighOrder
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E]
local notation "G" => unitary (E →L[𝕜] E)
local notation "ip" => @inner 𝕜 E _

def pairing (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (x z : E) (f ψ : E → ℝ) :=
  ∫ u : unitary (E →L[𝕜] E), f (u.val x) * ψ (u.val z) ∂uniform _

theorem symmetry {x z : E} (he : ‖x‖ = ‖z‖) (hs : ip x z = ip z x) (f ψ : E → ℝ) :
    pairing 𝕜 z x f ψ = pairing 𝕜 x z f ψ := by
  let v := rotation 𝕜 he
  have hv : v.val z = x := by
    have ht : ip (x-z) z = -ip (x-z) x := by
      rw [inner_sub_left,inner_sub_left,inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K,he,hs]
      ring
    rw [show v = rotation 𝕜 he from rfl,rotation_apply,ht]
    by_cases hn : ip (x-z) x = 0
    · have hh := relation (𝕜 := 𝕜) he
      rw [hn,map_zero,add_zero,inner_self_eq_zero] at hh
      simp [sub_eq_zero.mp hh]
    rw [neg_div,div_self hn,neg_smul,one_smul]
    abel
  unfold pairing
  rw [← integral_mul_right_eq_self (μ := uniform G)
    (fun u : G => f (u.val x) * ψ (u.val z)) v]
  apply integral_congr_ae
  filter_upwards with u
  change _ = f (u.val (v.val x)) * ψ (u.val (v.val z))
  rw [hv,show v.val x = z from rotation_self he]

variable [MeasurableSpace E] [BorelSpace E] {m r : ℕ}

theorem expansion (b : OrthonormalBasis (Index m r) 𝕜 E) (i : Fin m)
    {q : 𝕜} (hq : conj q * q * 2 = 1) (hr : conj q = q)
    {f ψ : E → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ y, |f y| ≤ C)
    (hm : Measurable ψ) {D : ℝ} (hD : ∀ y, ‖y‖ = 1 → |ψ y| ≤ D) :
    let x := b (left i)
    let y := b (rightCol i)
    (∫ u : G, pairTest b q f i u * ψ (u.val x) ∂uniform G) =
      pairing 𝕜 x x f ψ + pairing 𝕜 x y f ψ -
      (pairing 𝕜 x (q • (x+y)) f ψ + pairing 𝕜 x (q • (x-y)) f ψ) := by
  intro x y
  have hx : ‖x‖ = 1 := b.norm_eq_one _
  have hy : ‖y‖ = 1 := b.norm_eq_one _
  have ho : ip x y = 0 := b.orthonormal.2 (by simp [left,rightCol])
  have ho' : ip y x = 0 := b.orthonormal.2 (by simp [left,rightCol])
  have hrot := (orthogonal hq b.orthonormal (fun _ => true)).1
  have hp : ‖q • (x+y)‖ = 1 := hrot (left i)
  have hn : ‖q • (x-y)‖ = 1 := hrot (rightCol i)
  have hp' : ip x (q • (x+y)) = ip (q • (x+y)) x := by
    simp [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,hr,ho,ho']
  have hn' : ip x (q • (x-y)) = ip (q • (x-y)) x := by
    simp [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,hr,ho,ho']
  let g (z : E) (u : G) := f (u.val z) * ψ (u.val x)
  have hi (z : E) : Integrable (g z) (uniform G) := by
    apply OrbitLaw.bounded_integral
      ((hf.comp (eval_cont z).measurable).mul (hm.comp (eval_cont x).measurable)) (C := C*D)
    intro u
    rw [abs_mul]
    exact mul_le_mul (hc _) (hD _ ((unitary.norm_map u _).trans hx)) (abs_nonneg _)
      ((abs_nonneg _).trans (hc x))
  rw [← symmetry (hx.trans hy.symm) (ho.trans ho'.symm),
    ← symmetry (hx.trans hp.symm) hp', ← symmetry (hx.trans hn.symm) hn']
  change _ = (∫ u, g x u ∂uniform G) + (∫ u, g y u ∂uniform G) -
    ((∫ u, g (q • (x+y)) u ∂uniform G) + (∫ u, g (q • (x-y)) u ∂uniform G))
  rw [← integral_add (hi x) (hi y),← integral_add (hi _) (hi _),
    ← integral_sub (f := fun u => g x u + g y u) (g := fun u => g (q • (x+y)) u + g (q • (x-y)) u)
      ((hi x).add (hi y)) ((hi _).add (hi _))]
  apply integral_congr_ae
  filter_upwards with u
  simp [pairTest,defect,g,x,y,map_smul,sub_mul,add_mul]

theorem defect_bound (p : Plan) (b : OrthonormalBasis (Index m r) 𝕜 E) (i : Fin m)
    (hd : p.d = m+m+r) (hr : r ≤ m) {q : 𝕜} (hq : conj q * q * 2 = 1) (hreal : conj q = q)
    {f ψ : E → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ y, |f y| ≤ C)
    {B : ℝ} (h : ∀ v : OrthonormalBasis (Fin p.d) 𝕜 E, |∑ k, f (v k)| ≤ B)
    (hm : Measurable ψ) {D : ℝ} (hD : ∀ y, ‖y‖ = 1 → |ψ y| ≤ D)
    {n : ℕ} (hn : 2 ≤ n)
    (h₄ : (p.d:ℝ)^2 * (∫ z, ψ z ^ 4 ∂sphere 𝕜 (b (left i))) ≤ (5*(n:ℝ)*8^n)^4)
    {g : ℕ → ℕ → ℝ}
    (he : let x := b (left i)
          let y := b (rightCol i)
          pairing 𝕜 x x f ψ = g n 0 ∧ pairing 𝕜 x y f ψ = g 0 n ∧
          pairing 𝕜 x (q • (x+y)) f ψ = mix n g ∧
          pairing 𝕜 x (q • (x-y)) f ψ = mix n g) :
    |g n 0 + g 0 n - 2 * mix n g| ≤
      25*(n:ℝ)*8^n*(B / (p.d:ℝ)^(5/4:ℝ)) := by
  let x := b (left i)
  have hψ : Measurable (fun u : G => ψ (u.val x)) := hm.comp (eval_cont x).measurable
  have hi : Integrable (fun u : G => ψ (u.val x) ^ 4) (uniform G) := by
    apply OrbitLaw.bounded_integral (hψ.pow_const 4) (C := D^4)
    intro u
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD _ ((unitary.norm_map u _).trans
      (b.norm_eq_one _))) _
  have hdp : (0:ℝ) < p.d := by exact_mod_cast (show 0 < p.d by nlinarith [p.threshold,p.order])
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hu,hv⟩ := budget b hd hr hq hf h i
  rw [sphere,integral_map (eval_cont _).measurable.aemeasurable
    (hm.pow_const 4).aestronglyMeasurable] at h₄
  have H := correlation hdp (show 0 < 5*(n:ℝ)*8^n by positivity)
    (measurable_pair b q hf i) hu hv hψ hi h₄
  have hx := expansion b i hq hreal hf hc hm hD
  dsimp only at he hx
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2,← two_mul] at hx
  rw [← hx]
  convert H using 1
  ring

end ProjectiveMomentLifting.PlaneBudget
