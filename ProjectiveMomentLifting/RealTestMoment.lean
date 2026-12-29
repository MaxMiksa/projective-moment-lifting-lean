import ProjectiveMomentLifting.RealTestSpin
import ProjectiveMomentLifting.RealTestLists

noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound
open Haar
set_option maxHeartbeats 1500000

variable {F : ℝ × ℝ → ℝ} {a x w : Space}

theorem sphereInt (a : Space) {g : Space → ℝ} (h : Continuous g) :
    Integrable g (sphere ℝ a) :=
  (integrable_map_measure h.aestronglyMeasurable (eval_cont a).measurable.aemeasurable).mpr
    (compactInt (h.comp (eval_cont a)))

theorem sphereTurn (a : Space) (u : Rot) {g : Space → ℝ} (h : Continuous g) :
    (∫ y, g (u.val y) ∂sphere ℝ a) = ∫ y, g y ∂sphere ℝ a := by
  rw [← integral_map u.val.continuous.measurable.aemeasurable h.aestronglyMeasurable, invariant]

theorem halfDisintegrate (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (ho : @inner ℝ Space _ x w = 0) {f : Space → ℝ} (hf : Continuous f) (hp : Phase f ℝ)
    {b : ℝ → ℝ} (hb : Continuous b) :
    (∫ u in (0:ℝ)..1, b (u^2) * Haar.profile ℝ x w f (u^2)) =
      ∫ y, b (height ℝ x y)*f y ∂sphere ℝ a := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hb.abs.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace
    (Metric.sphere (0:Space) 1))).bddAbove_image hf.abs.continuousOn
  let g (y : Space) := if ‖y‖ = 1 then f y else 0
  have hg : Measurable g :=
    Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet hf.measurable measurable_const
  have hg' : Phase g ℝ := by
    intro c hc y
    simp [g,norm_smul,hc,hp c hc]
  have hgB (y) : |g y| ≤ max C 0 := by
    unfold g
    split
    next hy => exact le_max_of_le_left (hC (mem_image_of_mem _ (by simpa using hy)))
    next => simp
  have e := disintegrate hx hw ho ha hg' hg hgB hb.measurable
    (fun t ht => hB (mem_image_of_mem _ ht))
  obtain ⟨d,hd⟩ := Positive.basis_through (𝕜 := ℝ) (by simp [Space]) (0 : Fin 3) hx
  have q := Dirichlet.sphere_marginal d ha (by simp) 0
  rw [hd,Dirichlet.real_shape,Beta.base,Fintype.card_fin] at q
  norm_num at q
  rw [q,halfLaw] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have ht : u^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hu.1,hu.2]⟩
    have hm := (meridian_spec hx hw ho ht).1
    simp [Haar.profile,Haar.average,g,unitary.norm_map,hm]
  · apply integral_congr_ae
    filter_upwards [Haar.support (𝕜 := ℝ) ha] with y hy
    simp [g,hy]

def quarter (x : Space) := (spin (π/2)).val x
def sixth (x : Space) := (spin (π/6)).val x

theorem quarterAlt (h : Test F) (hy : ‖x‖ = 1) :
    evalTest F (quarter x) = -evalTest F x := by
  have hu : ∀ y, ‖y‖ = 1 → ‖sixth y‖ = 1 := fun y e => (unitary.norm_map _ _).trans e
  have e : quarter x = sixth (sixth (sixth x)) := by
    unfold quarter sixth
    rw [show π/2 = π/6+(π/6+π/6) by ring,spin_add,spin_add]
  have s (z : Space) (hz : ‖z‖ = 1) : evalTest F (sixth z) = -evalTest F z := spinAlt h.alt hz
  rw [e,s _ (hu _ (hu _ hy)),s _ (hu _ hy),s _ hy,neg_neg]

theorem vanishing (h : Test F) (ha : ‖a‖ = 1) {g : Space → ℝ} (hg : Continuous g)
    (u : Rot) (hu : ∀ y, ‖y‖ = 1 → evalTest F (u.val y) = -evalTest F y) :
    (∫ y, g (u.val y)*evalTest F y ∂sphere ℝ a) =
      -(∫ y, g y*evalTest F y ∂sphere ℝ a) := by
  rw [← sphereTurn a u (hg.mul (eval_continuous h.cont)),← integral_neg]
  apply integral_congr_ae
  filter_upwards [Haar.support (𝕜 := ℝ) ha] with y hy
  simp only [hu y hy,mul_neg,neg_neg]

def quadratic (x y : Space) := (15*height ℝ x y - 3)/2

theorem quadCancel (h : Test F) (ha : ‖a‖ = 1) (x : Space) :
    (∫ y, quadratic x y * evalTest F y ∂sphere ℝ a) = 0 := by
  let g := quadratic x
  let d (y : Space) := g y + g (quarter (quarter y))
  have cg : Continuous g := by unfold g quadratic; have := height_cont (𝕜 := ℝ) x; fun_prop
  have cq : Continuous quarter := (spin _).val.continuous
  have cd : Continuous d := cg.add (cg.comp (cq.comp cq))
  have cs : Continuous sixth := (spin _).val.continuous
  have add (f k : Space → ℝ) (cf : Continuous f) (ck : Continuous k) :
      (∫ y, (f y + k y)*evalTest F y ∂sphere ℝ a) =
      (∫ y, f y*evalTest F y ∂sphere ℝ a) + ∫ y, k y*evalTest F y ∂sphere ℝ a := by
    simp_rw [add_mul]
    exact integral_add (sphereInt _ (cf.mul (eval_continuous h.cont)))
      (sphereInt _ (ck.mul (eval_continuous h.cont)))
  have v (f : Space → ℝ) (cf : Continuous f) :
      (∫ y, f (quarter y)*evalTest F y ∂sphere ℝ a) =
      -(∫ y, f y*evalTest F y ∂sphere ℝ a) :=
    vanishing h ha cf (spin (π/2)) (fun _ hy => quarterAlt h hy)
  have e2 : (∫ y, g (quarter (quarter y))*evalTest F y ∂sphere ℝ a) =
      (∫ y, g y*evalTest F y ∂sphere ℝ a) := by
    have e := v (fun z => g (quarter z)) (cg.comp cq)
    rw [v g cg,neg_neg] at e
    exact e
  have e1 := add g (fun z => g (quarter (quarter z))) cg (cg.comp (cq.comp cq))
  rw [e2] at e1
  change (∫ y, d y*evalTest F y ∂sphere ℝ a) = _ at e1
  have v1 := vanishing h ha cd (spin (π/6)) (fun _ hy => spinAlt h.alt hy)
  change (∫ y, d (sixth y)*evalTest F y ∂sphere ℝ a) = _ at v1
  have v2 := vanishing h ha (show Continuous (fun y => d (sixth y)) from cd.comp cs)
    (spin (π/6)) (fun _ hy => spinAlt h.alt hy)
  change (∫ y, d (sixth (sixth y))*evalTest F y ∂sphere ℝ a) =
    -(∫ y, d (sixth y)*evalTest F y ∂sphere ℝ a) at v2
  have v3 := v d cd
  have iden (y : Space) : d y + (d (sixth (sixth y)) + d (sixth (sixth y))) = (d (sixth y) + d (sixth y)) + d (quarter y) := by
    have ss (z : Space) : sixth (sixth z) = (spin (π/3)).val z := by
      unfold sixth; rw [← spin_add,show π/6+π/6=π/3 by ring]
    rw [ss]
    simp [d,g,quadratic,height,Fin.sum_univ_succ,← dot_inner,dot,unpack,quarter,sixth,spin_apply,point,
      cos_pi_div_two,sin_pi_div_two,cos_pi_div_six,sin_pi_div_six,cos_pi_div_three,sin_pi_div_three]
    <;> ring_nf
    <;> simp [Real.sq_sqrt]
    <;> ring
  have ee := add d (fun y => d (sixth (sixth y)) + d (sixth (sixth y))) cd
    ((cd.comp (cs.comp cs)).add (cd.comp (cs.comp cs)))
  simp_rw [iden] at ee
  rw [add (fun y => d (sixth y) + d (sixth y)) (fun y => d (quarter y))
    ((cd.comp cs).add (cd.comp cs)) (cd.comp cq),
    add (fun y => d (sixth y)) (fun y => d (sixth y)) (cd.comp cs) (cd.comp cs),
    add (fun y => d (sixth (sixth y))) (fun y => d (sixth (sixth y)))
      (cd.comp (cs.comp cs)) (cd.comp (cs.comp cs))] at ee
  change (∫ y, g y*evalTest F y ∂sphere ℝ a) = 0
  linarith only [ee,v1,v2,v3,e1]

theorem listAt (h : Test F) (hx : ‖x‖ = 1) : ListData (evalTest F x) := by
  obtain ⟨w,hw,ho⟩ := OrbitLaw.perpendicular (𝕜 := ℝ) (by simp [Space]) hx
  have e : Haar.profile ℝ x w (evalTest F) 1 = evalTest F x := by
    simp [Haar.profile,meridian,average_fixed]
  rw [← e]
  apply listIntegralBound (profileCont _ _ (eval_continuous h.cont)) (profileTriple h hx hw ho)
  have e' := halfDisintegrate hx hx hw ho (eval_continuous h.cont) (eval_phase F)
    (b := fun t => (15*t-3)/2) (by fun_prop)
  exact e'.trans (quadCancel h hx x)

theorem testLists (F : ℝ × ℝ → ℝ) (h : Test F) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ListData (axis F t) := by
  have e : ‖point (√t) 0 (√(1-t))‖ = 1 := by
    rw [unit_point]
    simp [point,Real.sq_sqrt ht.1,Real.sq_sqrt (sub_nonneg.mpr ht.2)]
  simpa [evalTest,axis,point,Real.sq_sqrt (sub_nonneg.mpr ht.2)] using listAt h e

end ProjectiveMomentLifting.JointBound
