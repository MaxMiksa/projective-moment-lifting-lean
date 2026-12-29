import ProjectiveMomentLifting.CyclicParity
import ProjectiveMomentLifting.SpectralPair

noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 1800000
variable {x w z : Space}

theorem low_average {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℝ → X → ℝ) (cf : Continuous (Function.uncurry f)) {n : ℕ}
    (hf : ∀ u, Low n (fun t => f t u)) :
    Low n (fun t => ∫ u, f t u ∂μ) := by
  constructor
  · simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := f) cf isCompact_univ
  intro g cg hg
  let k (r : ℝ) (u : X) := g (r^2) * f (r^2) u
  have ck : Continuous (Function.uncurry k) :=
    (cg.comp (continuous_fst.pow 2)).mul (cf.comp ((continuous_fst.pow 2).prodMk continuous_snd))
  have hi : Integrable (Function.uncurry k) ((volume.restrict (Icc (0:ℝ) 1)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ) ck.continuousOn
  have e (u : X) : (∫ r in Icc (0:ℝ) 1, k r u) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact (hf u).2 g cg hg
  simp only [ip, ← integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  rw [integral_integral_swap hi]
  simp only [e, integral_zero]

theorem low_congr {n : ℕ} {f g : ℝ → ℝ} (hf : Low n f) (cg : Continuous g)
    (he : EqOn f g (Icc 0 1)) : Low n g := by
  refine ⟨cg, fun u cu hu => ?_⟩
  rw [← hf.2 u cu hu]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  dsimp only
  rw [he (show r^2 ∈ Icc (0:ℝ) 1 from ⟨sq_nonneg _, by nlinarith [hr.1,hr.2]⟩)]

def axial (z : Space) (p : List ℤ) (y : Space) := ev (height ℝ z y) p

theorem axial_cont (z : Space) (p : List ℤ) : Continuous (axial z p) :=
  (continuous_ev p).comp (height_cont z)

theorem axial_phase (z : Space) (p : List ℤ) : Phase (axial z p) ℝ := by
  intro c hc y
  simp [axial, height, inner_smul_right, norm_mul, hc]

theorem low_lat (p : List ℤ) (a b : ℝ) :
    Low p.length (fun t => (ev (lat a b t) p + ev (lat a (-b) t) p)/2) := by
  obtain ⟨f,g,hf,_,h⟩ := decomposition p a b
  apply low_congr hf
  · have e (v : ℝ) : Continuous (fun t => ev (lat a v t) p) :=
      (continuous_ev p).comp (show Continuous (lat a v) by unfold lat; fun_prop)
    exact ((e b).add (e (-b))).div_const _
  intro t ht
  dsimp only
  rw [h t ht b rfl, h t ht (-b) (neg_sq _)]
  ring


def sample (x z : Space) (p : List ℤ) (v : Space) (t : ℝ) (u : fixer ℝ x) :=
  axial z p (u.val.val (meridian ℝ x v t))

set_option maxHeartbeats 320000

theorem sample_cont (x z : Space) (p : List ℤ) (v : Space) :
    Continuous (Function.uncurry (sample x z p v)) := by
  have cm : Continuous (fun y : ℝ × fixer ℝ x => meridian ℝ x v y.1) :=
    (meridian_cont (𝕜 := ℝ) x v).comp continuous_fst
  exact (axial_cont z p).comp ((action_cont (𝕜 := ℝ) x).comp (cm.prodMk continuous_snd))

theorem sample_eq (x z : Space) (p : List ℤ) (v : Space) (t : ℝ) (u : fixer ℝ x) :
    sample x z p v t u = ev (lat ⟪z,x⟫ ⟪z,u.val.val v⟫ t) p := by
  have e : u.val.val x = x := u.property
  simp [sample, axial, height, meridian, map_smul, e, inner_add_right,
    inner_smul_right, lat]

theorem sample_int (x z : Space) (p : List ℤ) (v : Space) (t : ℝ) :
    Integrable (sample x z p v t) (uniform (fixer ℝ x)) := by
  apply compactInt
  have h : Continuous (fun u : fixer ℝ x => (t,u)) := continuous_const.prodMk continuous_id'
  have e := (sample_cont x z p v).comp h
  simpa only [Function.comp_def, Function.uncurry] using e

theorem flip_profile (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫ = 0)
    (z : Space) (p : List ℤ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Haar.profile ℝ x (-w) (axial z p) t = Haar.profile ℝ x w (axial z p) t := by
  obtain ⟨hn,he⟩ := meridian_spec (𝕜 := ℝ) hx hw ho ht
  have h' := profile_eq (𝕜 := ℝ) hx (show ‖-w‖ = 1 by rw [norm_neg,hw])
    (show ⟪x,-w⟫ = 0 by rw [inner_neg_right,ho,neg_zero]) (axial_phase z p) hn
  rw [he] at h'
  exact h'

theorem low_profile (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪x,w⟫ = 0)
    (z : Space) (p : List ℤ) :
    Low p.length (Haar.profile ℝ x w (axial z p)) := by
  let F := sample x z p
  have h (u : fixer ℝ x) : Low p.length (fun t => (F w t u + F (-w) t u)/2) := by
    simp only [F, sample_eq, map_neg, inner_neg_right]
    exact low_lat p ⟪z,x⟫ ⟪z,u.val.val w⟫
  have cc : Continuous (Function.uncurry (fun t u => (F w t u + F (-w) t u)/2)) :=
    ((sample_cont x z p w).add (sample_cont x z p (-w))).div_const 2
  have la := low_average (uniform (fixer ℝ x)) (fun t u => (F w t u + F (-w) t u)/2) cc h
  refine low_congr la (profileCont x w (axial_cont z p)) ?_
  intro t ht
  dsimp only [F]
  rw [integral_div, integral_add (sample_int x z p w t) (sample_int x z p (-w) t)]
  change (Haar.profile ℝ x w (axial z p) t + Haar.profile ℝ x (-w) (axial z p) t)/2 = _
  rw [flip_profile hx hw ho z p ht, add_self_div_two]

end ProjectiveMomentLifting.Cyclic
