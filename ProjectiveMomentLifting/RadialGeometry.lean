import ProjectiveMomentLifting.MovingPrice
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

def K (d n : ℕ) (t : ℝ) := (d:ℝ)*((1+(d:ℝ)/n)*t-1/(n:ℝ))
def H {c : Chart 𝕜 E} (x y : Rays c) := height 𝕜 x.val y.val


lemma K_cont (d n : ℕ) : Continuous (K d n) := by unfold K; fun_prop

def sample (u : G) := u.val c.a

omit [FiniteDimensional 𝕜 E] [BorelSpace E] in
lemma sample_unit (u : G) : ‖sample c u‖ = 1 := (unitary.norm_map u _).trans c.ha

omit [FiniteDimensional 𝕜 E] [BorelSpace E] in
lemma sample_cont : Continuous (sample c) := eval_cont _

def h (y : E) (u : G) := height 𝕜 y (sample c u)

omit [FiniteDimensional 𝕜 E] [BorelSpace E] in
lemma h_cont (y : E) : Continuous (h c y) :=
  (height_cont y).comp (sample_cont c)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
lemma height_symm (x y : E) : height 𝕜 x y = height 𝕜 y x := by
  rw [height,height,norm_inner_symm]

include b in
lemma marginal {n : ℕ} (shape : GammaRatio.shape 𝕜 = 1/(n:ℝ)) {y : E} (hy : ‖y‖ = 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u : G, f (h c y u) ∂uniform G) = ∫ t, f t ∂Beta.base p.d (1/(n:ℝ)) := by
  have hd := p.valid
  let i : Fin p.d := ⟨0,by omega⟩
  obtain ⟨a,ha⟩ := Positive.basis_through (𝕜 := 𝕜)
    (show Module.finrank 𝕜 E = Fintype.card (Fin p.d) by
      rw [← Concrete.dimension b,Fintype.card_fin]) i hy
  have e := Dirichlet.sphere_marginal a c.ha (by rw [Fintype.card_fin];omega) i
  rw [ha,Fintype.card_fin,shape] at e
  rw [← e,integral_map (height_cont y).measurable.aemeasurable hf.measurable.aestronglyMeasurable,
    sphere]
  exact (integral_map (eval_cont (𝕜 := 𝕜) c.a).measurable.aemeasurable
    (hf.comp (height_cont (𝕜 := 𝕜) y)).measurable.aestronglyMeasurable).symm

def J (f g : ℝ → ℝ) (y z : E) :=
  ∫ u : G, f (h c y u)*g (h c z u) ∂uniform G

omit [BorelSpace E]
lemma rotate_J (f g : ℝ → ℝ) (y z : E) (v : G) :
    J c f g (v.val y) (v.val z) = J c f g y z := by
  unfold J
  rw [← integral_mul_left_eq_self (μ := uniform G)
    (fun u => f (h c (v.val y) u)*g (h c (v.val z) u)) v]
  have e (x : E) (u : G) : h c (v.val x) (v*u) = h c x u :=
    congrArg (fun a : 𝕜 => ‖a‖^2) (unitary.inner_map_map v x (sample c u))
  simp only [e]

lemma parallel_J (f g : ℝ → ℝ) (y : E) {x z : E} (hn : ‖x‖ = ‖z‖)
    (ht : height 𝕜 y x = height 𝕜 y z) : J c f g y x = J c f g y z := by
  have he : ‖ip y x‖ = ‖ip y z‖ := by
    unfold height at ht
    nlinarith [norm_nonneg (ip y x),norm_nonneg (ip y z)]
  obtain ⟨a,ha,ea⟩ : ∃ a : 𝕜, ‖a‖ = 1 ∧ ip y x = a * ip y z := by
    by_cases hz : ip y z = 0
    · rw [hz,norm_zero,norm_eq_zero] at he
      exact ⟨1,norm_one,by rw [hz,he,mul_zero]⟩
    exact ⟨_,by rw [norm_div,he,div_self (norm_ne_zero_iff.mpr hz)],(div_mul_cancel₀ _ hz).symm⟩
  have hn' : ‖x‖ = ‖a • z‖ := by rw [norm_smul,ha,one_mul,hn]
  have hi : ip (x - a • z) y = 0 := by
    rw [← inner_conj_symm, inner_sub_right, inner_smul_right, ea, sub_self,map_zero]
  have hy : (rotation 𝕜 hn').val y = y := by
    rw [rotation_apply,hi,zero_div,zero_smul,sub_zero]
  rw [← rotate_J c f g y x (rotation 𝕜 hn'),hy,rotation_self]
  simp [J,h,height,inner_smul_left,norm_mul,ha]

lemma exchange (f g : ℝ → ℝ) {y z : E} (he : ‖y‖ = ‖z‖) :
    J c f g y z = J c f g z y := by
  let v := rotation 𝕜 he
  have a : v.val y = z := rotation_self _
  rw [← rotate_J c f g y z v,a]
  apply parallel_J c f g z ((unitary.norm_map v z).trans he.symm)
  calc
    _ = height 𝕜 (v.val y) (v.val z) := by rw [a]
    _ = height 𝕜 y z := congrArg (fun r : 𝕜 => ‖r‖^2) (unitary.inner_map_map v y z)
    _ = _ := height_symm _ _
