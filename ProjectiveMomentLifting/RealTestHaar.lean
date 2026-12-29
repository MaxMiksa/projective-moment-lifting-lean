import ProjectiveMomentLifting.OrbitLaw
import ProjectiveMomentLifting.JointBound

noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound
open Haar

set_option maxHeartbeats 1000000

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Rot := unitary (Space →L[ℝ] Space)
def point (a b c : ℝ) : Space := !₂[a,b,c]
def unpack (x : Space) : Vec := (x 0,x 1,x 2)
def evalTest (F : ℝ × ℝ → ℝ) (x : Space) := F (x 1 ^2,x 2 ^2)

theorem dot_inner (x y : Space) : dot (unpack x) (unpack y) = @inner ℝ Space _ x y := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, dot, unpack, RCLike.inner_apply]
  ring

theorem unit_point (x : Space) : ‖x‖ = 1 ↔ x 0 ^2 + x 1 ^2 + x 2 ^2 = 1 := by
  have h := dot_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  unfold dot unpack at h
  constructor <;> intro a <;> nlinarith [norm_nonneg x]

variable {F : ℝ × ℝ → ℝ}

theorem eval_continuous (h : Continuous F) : Continuous (evalTest F) :=
  h.comp ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous).pow 2).prodMk
    ((EuclideanSpace.proj 2).continuous.pow 2))

theorem eval_phase (F : ℝ × ℝ → ℝ) : Phase (evalTest F) ℝ := by
  intro c hc x
  have hh : c^2 = 1 := by rw [← sq_abs, ← Real.norm_eq_abs, hc,one_pow]
  simp [evalTest, mul_pow, hh]

theorem eval_frame (h : FrameBound F) {v : Fin 3 → Space} (hv : Orthonormal ℝ v) :
    |evalTest F (v 0) + evalTest F (v 1) + evalTest F (v 2)| ≤ 1 := by
  apply h (unpack (v 0)) (unpack (v 1)) (unpack (v 2))
  simp only [orthogonal, dot_inner, orthonormal_iff_ite.mp hv]
  norm_num
  decide

theorem compactInt {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem profileCont (x w : Space) {f : Space → ℝ} (hf : Continuous f) :
    Continuous (Haar.profile ℝ x w f) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := uniform (fixer ℝ x)) (f := fun y (u : fixer ℝ x) => f (u.val.val y))
    (hf.comp (action_cont x)) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h.comp (meridian_cont x w)

theorem prescribedTriple {x : Space} (hx : ‖x‖ = 1)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a+b+c = 1) :
    ∃ v : Fin 3 → Space, Orthonormal ℝ v ∧
      height ℝ x (v 0) = a ∧ height ℝ x (v 1) = b ∧ height ℝ x (v 2) = c := by
  suffices hh : ∀ n : ℕ, Module.finrank ℝ Space = n → ∀ p : Fin n → ℝ,
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ v : Fin n → Space, Orthonormal ℝ v ∧ ∀ i, height ℝ x (v i) = p i by
    obtain ⟨v,hv,hh'⟩ := hh 3 (by simp [Space]) ![a,b,c]
      (by intro i; fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_succ,add_assoc] using he)
    exact ⟨v,hv,hh' 0,hh' 1,hh' 2⟩
  rintro _ rfl p hn hs
  obtain ⟨v,_,hv,hv'⟩ := OrbitLaw.prescribed (𝕜 := ℝ) hx (fun _ : ℝ => p)
    (fun _ => measurable_const) (fun _ => hn) (fun _ => hs)
  exact ⟨v 0,hv 0,hv' 0⟩

theorem profileTriple (h : Test F) {x w : Space} (hx : ‖x‖ = 1)
    (hw : ‖w‖ = 1) (ho : @inner ℝ Space _ x w = 0)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a+b+c = 1) :
    |Haar.profile ℝ x w (evalTest F) a + Haar.profile ℝ x w (evalTest F) b +
      Haar.profile ℝ x w (evalTest F) c| ≤ 1 := by
  obtain ⟨v,hv,rfl,rfl,rfl⟩ := prescribedTriple hx a b c ha hb hc he
  let μ := uniform (fixer ℝ x)
  let g (i : Fin 3) (u : fixer ℝ x) := evalTest F (u.val.val (v i))
  have hi (i) : Integrable (g i) μ := compactInt
    ((eval_continuous h.cont).comp ((eval_cont (v i)).comp continuous_subtype_val))
  have b := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun u => g 0 u + g 1 u + g 2 u) (C := 1)
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      exact eval_frame h.frame (OrbitLaw.rotate_basis hv u.val))
  dsimp only at b
  rw [integral_add (f := fun u => g 0 u + g 1 u) ((hi 0).add (hi 1) : Integrable (fun u => g 0 u + g 1 u) μ) (hi 2),integral_add (hi 0) (hi 1),
    Real.norm_eq_abs,one_mul] at b
  simp only [profile_eq hx hw ho (eval_phase F) (hv.1 _)]
  simp only [μ,Measure.real,measure_univ,ENNReal.toReal_one] at b
  exact b

theorem halfLaw (g : ℝ → ℝ) :
    (∫ t, g t ∂Beta.law (1/2) 1) = ∫ u in (0:ℝ)..1, g (u^2) := by
  have eq (f : ℝ → ℝ) : (∫ t in Ioo (0:ℝ) 1, Beta.weight (1/2) 1 t * f t) =
      2 * ∫ u in (0:ℝ)..1, f (u^2) := by
    have im : (fun x : ℝ => x^2) '' Ioo (0:ℝ) 1 = Ioo 0 1 := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        dsimp only
        exact ⟨by nlinarith [hx.1],by nlinarith [hx.1,hx.2]⟩
      · intro hy
        exact ⟨√y,⟨Real.sqrt_pos.mpr hy.1, by nlinarith [Real.sq_sqrt hy.1.le,hy.2]⟩,
          Real.sq_sqrt hy.1.le⟩
    have e := integral_image_eq_integral_abs_deriv_smul
      (f := fun x : ℝ => x^2) (f' := fun x => 2*x) measurableSet_Ioo
      (s := Ioo (0:ℝ) 1)
      (by intro x _; simpa using ((hasDerivAt_id' x).pow 2).hasDerivWithinAt (s := Ioo (0:ℝ) 1))
      (by intro x hx y hy e; dsimp at e; nlinarith [hx.1,hy.1])
      (fun t => Beta.weight (1/2) 1 t * f t)
    rw [im] at e
    rw [e, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' := hu.1
    rw [smul_eq_mul,abs_of_pos (by positivity),Beta.weight,sub_self,Real.rpow_zero,mul_one,
      show (1/2:ℝ)-1 = -(1/2) by ring,Real.rpow_neg (sq_nonneg _),← Real.sqrt_eq_rpow,
      Real.sqrt_sq hu'.le]
    field_simp
    ring
  have hz := eq (fun _ => 1)
  norm_num at hz
  change Beta.Z (1/2) 1 = 2 at hz
  rw [Beta.integral_law (by norm_num) (by norm_num),eq,hz]
  ring

end ProjectiveMomentLifting.JointBound
