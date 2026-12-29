import ProjectiveMomentLifting.WeightedBeta

noncomputable section
namespace ProjectiveMomentLifting.Weighted
open MeasureTheory Real Set
set_option maxHeartbeats 1200000


abbrev Triple := Fin 3 → ℝ
def shapes (b : ℝ) : Triple := ![1/2,b,b]
def flat : Triple := fun _ => 1/2
def tilted : Triple := shapes 1

theorem flatPos (i : Fin 3) : 0 < flat i := by norm_num [flat]
theorem shapesPos {b : ℝ} (hb : 0 < b) (i : Fin 3) : 0 < shapes b i := by
  fin_cases i <;> simp [shapes,hb]
theorem tiltedPos : ∀ i, 0 < tilted i := shapesPos one_pos

local instance : IsProbabilityMeasure (Dirichlet.law flat) := Dirichlet.probability flatPos
local instance : IsProbabilityMeasure (Dirichlet.law tilted) := Dirichlet.probability tiltedPos

def chart (r t : ℝ) : Triple := ![r,(1-r)*t,(1-r)*(1-t)]

theorem splitIntegral {b : ℝ} (hb : 0 < b) {f : Triple → ℝ} (hm : Measurable f)
    (hi : Integrable f (Dirichlet.law (shapes b))) :
    (∫ p, f p ∂Dirichlet.law (shapes b)) =
    ∫ r, (∫ t, f (chart r t) ∂Beta.law b b) ∂Beta.law (1/2) (b+b) := by
  let w : Fin 2 → ℝ := fun _ => b
  have hw : ∀ i, 0 < w i := fun _ => hb
  have htail : shapes b ∘ Fin.succ = w := by funext i; fin_cases i <;> rfl
  have htot : Dirichlet.total w = b+b := by simp [Dirichlet.total,w,Fin.sum_univ_two,two_mul]
  have hfirst : shapes b 0 = 1/2 := rfl
  haveI := Dirichlet.probability hw
  haveI := Beta.probability hb hb
  haveI := Beta.probability (show (0:ℝ) < 1/2 by norm_num) (add_pos hb hb)
  rw [Dirichlet.stick_breaking (shapesPos hb),htail,htot,hfirst] at hi ⊢
  rw [integrable_map_measure hm.aestronglyMeasurable
    Dirichlet.measurable_prepend.aemeasurable] at hi
  rw [integral_map Dirichlet.measurable_prepend.aemeasurable hm.aestronglyMeasurable,
    integral_prod (fun x => f (Dirichlet.prepend x)) hi]
  apply integral_congr_ae
  filter_upwards with r
  have ht : Dirichlet.total (w ∘ Fin.succ) = b := by
    simp [Dirichlet.total,w]
  have hw' : ∀ i, 0 < (w ∘ Fin.succ) i := fun _ => hb
  have m : Measurable (fun q : Fin 2 → ℝ => f (Dirichlet.prepend (r,q))) :=
    hm.comp (Dirichlet.measurable_prepend.comp (measurable_const.prodMk measurable_id))
  rw [Dirichlet.stick_breaking hw,ht,show w 0 = b from rfl,
    Dirichlet.singleton hw',Measure.prod_dirac,
    integral_map Dirichlet.measurable_prepend.aemeasurable m.aestronglyMeasurable,
    integral_map (show Measurable (fun x : ℝ => (x,fun _ : Fin 1 => (1:ℝ))) from measurable_id.prodMk measurable_const).aemeasurable
      (show Measurable (fun x : ℝ × (Fin 1 → ℝ) => f (Dirichlet.prepend (r,Dirichlet.prepend x))) from m.comp Dirichlet.measurable_prepend).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with t
  change f (Dirichlet.prepend (r,Dirichlet.prepend (t,fun _ : Fin 1 => (1:ℝ)))) = _
  congr 1
  funext i
  fin_cases i
  · rfl
  · rfl
  · change (1-r)*((1-t)*1) = (1-r)*(1-t)
    rw [mul_one]

def edge (p : Triple) := √(p 1) * √(p 2)

theorem edgeMeas : Measurable edge := by unfold edge; fun_prop

theorem tilt {f : Triple → ℝ} (hm : Measurable f)
    (hi : Integrable (fun p => edge p * f p) (Dirichlet.law flat))
    (hj : Integrable f (Dirichlet.law tilted)) :
    (∫ p, edge p * f p ∂Dirichlet.law flat) =
      2/(3*π) * ∫ p, f p ∂Dirichlet.law tilted := by
  have he : flat = shapes (1/2) := by funext i; fin_cases i <;> rfl
  rw [he] at hi ⊢
  rw [splitIntegral (by norm_num) (edgeMeas.mul hm) hi,
    show (1/2:ℝ)+1/2 = 1 by norm_num, tilted, splitIntegral one_pos hm hj,
    Beta.tilt_right (by norm_num) one_pos]
  rw [← mul_assoc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Beta.support _ _] with r hr
  trans (1-r) * ∫ t, √t * √(1-t) * f (chart r t) ∂Beta.law (1/2) (1/2)
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    have h := (sub_pos.mpr hr.2).le
    change √((1-r)*t) * √((1-r)*(1-t)) * _ = _
    rw [sqrt_mul h,sqrt_mul h]
    linear_combination (√t * √(1-t) * f (chart r t)) * sq_sqrt h
  · rw [angularTilt (fun t => f (chart r t))]
    ring

end ProjectiveMomentLifting.Weighted
