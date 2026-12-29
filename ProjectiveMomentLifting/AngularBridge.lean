import ProjectiveMomentLifting.AngularMarginal
import ProjectiveMomentLifting.AngularLift
import ProjectiveMomentLifting.RealCeiling

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {F G : ℝ × ℝ → ℝ} {g : ℝ → ℝ}

def D (t s : ℝ) := den (t,s)
def H (t : ℝ) := level t
def A := ∫ t, H t ∂arcsine

theorem Dsymm (t s : ℝ) : D t (1-s) = D t s := by
  unfold D den
  simp only [sub_sub_cancel,mul_comm (1-s)]

theorem marginal (t : ℝ) : (∫ s in (0:ℝ)..1, D t s) = H t := layer_eq t
theorem mass : (∫ t, H t ∂arcsine) = A := rfl
theorem continuousH : Continuous H := level_cont
theorem Dpos {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ D t s := den_pos ht hs

def raw (p : ℝ × ℝ) := p.2 * D p.1 (p.2^2)
def weighted (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := F p * D p.1 p.2

theorem weightedCont (hf : Continuous F) : Continuous (weighted F) := hf.mul cden

theorem push (hf : Continuous F) :
    avg (weighted F) = 2 * avg (fun p => sample F p * raw p) := by
  rw [← avgMul]
  unfold avg
  apply integral_congr_ae
  filter_upwards with t
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (f := fun x : ℝ => x^2) (f' := fun x => 2*x)
    (by intro x _; simpa using (hasDerivAt_id' x).pow 2)
    (by fun_prop) (slice (weightedCont hf) t)
  simp only [zero_pow (by decide : 2 ≠ 0), one_pow, Function.comp_apply] at h
  unfold layer
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [weighted, sample, raw]
  ring

theorem pairSymm (F : ℝ × ℝ → ℝ) :
    avg (weighted (fun p => F (p.1,1-p.2))) = avg (weighted F) := by
  unfold avg layer weighted
  apply integral_congr_ae
  filter_upwards with t
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun s => F (t,s) * D t s) 1
  simpa only [sub_self, sub_zero, Dsymm] using e

theorem joint (hg : Continuous g) (hf : Continuous F)
    (hframe : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
      g t + F (t,s) + F (t,1-s) ≤ 1) :
    (∫ t, g t * H t ∂arcsine) + 4 * avg (fun p => sample F p * raw p) ≤ A := by
  have h1 := weightedCont (F := fun p => g p.1) (by fun_prop)
  have h2 := weightedCont hf
  have h3 := weightedCont (F := fun p => F (p.1,1-p.2)) (by fun_prop)
  have h := avgMono ((h1.add h2).add h3) cden (by
    intro t ht s hs
    unfold weighted
    rw [← add_mul, ← add_mul]
    exact mul_le_of_le_one_left (by linarith [Dpos ht hs]) (hframe t ht s hs))
  rw [avgAdd (h1.add h2) h3, avgAdd h1 h2, pairSymm, push hf] at h
  have e : avg (weighted (fun p => g p.1)) = ∫ t, g t * H t ∂arcsine := by
    simp only [avg, layer, weighted, intervalIntegral.integral_const_mul, marginal]
  have d : avg (fun p => D p.1 p.2) = A := by simp only [avg, layer, marginal, mass]
  change avg den = A at d
  rw [e, d] at h
  linarith


theorem pure (hg : Continuous g)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, g 1 ≤ 1 + g t + g (1-t))
    (hu : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ 4) :
    g 1 * A ≤ A + 2*(∫ t, g t * H t ∂arcsine) + 5 := by
  have hc := continuousH
  have h1 := hg.mul hc
  have hg' : Continuous (fun t => g (1-t)) := by fun_prop
  have h2 := hg'.mul hc
  have h3 : Continuous (fun t => g t * H (1-t)) := by fun_prop
  have h := integral_mono_ae
    (integrable (f := fun t => g 1 * H t) (by fun_prop))
    (integrable ((hc.add h1).add h2)) (by
      filter_upwards [support] with t ht
      have ht' := Ioo_subset_Icc_self ht
      have hn : 0 ≤ H t := by
        rw [← marginal]
        apply intervalIntegral.integral_nonneg zero_le_one
        intro s hs
        linarith [Dpos ht' hs]
      linarith [mul_le_mul_of_nonneg_right (hp t ht') hn])
  rw [integral_const_mul, betaAdd (hc.add h1) h2, betaAdd hc h1, mass] at h
  have e := reflect (fun t => g (1-t) * H t)
  simp only [sub_sub_cancel] at e

  let e2 (t : ℝ) := (H t - H (1-t))^2
  have c2 : Continuous e2 := by unfold e2; fun_prop
  have k := integral_mono_ae (integrable h3)
    (integrable (h1.add ((continuous_const (y := (4:ℝ))).add c2))) (by
      filter_upwards [support] with t ht
      have ht' := Ioo_subset_Icc_self ht
      have b := abs_le.mp (hu t ht')
      change g t * H (1-t) ≤ g t * H t + (4+e2 t)
      unfold e2
      nlinarith [sq_nonneg (g t + 2*(H t-H (1-t)))])
  rw [betaAdd h1 (continuous_const.add c2),betaAdd continuous_const c2,integral_const] at k
  simp at k
  have err : (∫ t, e2 t ∂arcsine) ≤ 1 := level_error
  linarith

def liftU (p : ℝ × ℝ) := p.1 * val (p.1^2) p.2 lifted

theorem liftContinuous : Continuous liftU := continuous_fst.mul ((cont_val lifted).comp
  (show Continuous (fun p : ℝ × ℝ => (p.1^2,p.2)) by fun_prop))

theorem liftIdentity (p : ℝ × ℝ) : liftU (chart p) = raw p := by
  have e := lift_eq (p.2^2) p.1 0 coeff coeff_valid
  rw [lifted_eq,pow_zero,one_mul] at e
  exact congrArg (p.2 * ·) e.symm

def projection (θ r : ℝ) := alternate (fun i => liftU (polar θ r i))

theorem projectionCont : Continuous (fun p : ℝ × ℝ => projection p.1 p.2) := by
  have h := liftContinuous
  unfold projection alternate polar
  fun_prop

/-- Change of sphere coordinates, independently of the test function. -/
theorem sixIdentity (a b : ℝ) (h : Alternates F)
    {θ r : ℝ} (ht : θ ∈ Icc (0:ℝ) (π/6)) (hr : r ∈ Icc (0:ℝ) 1) :
    circle (fun p => a^2*F p^2 + (2*a*b)*(F p*liftU p)) (θ,r) =
      a^2*F (polar θ r 0)^2 + (2*a*b)*(F (polar θ r 0)*projection θ r) := by
  simp only [circle, six, projection, alternate]
  rw [h θ ht r hr 4, h θ ht r hr 3, h θ ht r hr 2, h θ ht r hr 1, h θ ht r hr 0]
  ring


def normSq := 6/π * ∫ θ in (0:ℝ)..π/6, ∫ r in (0:ℝ)..1, projection θ r ^ 2

theorem sectorLower (hf : Continuous F) (b : ℝ)
    (h : ∀ θ ∈ Icc (0:ℝ) (π/6), ∀ r ∈ Icc (0:ℝ) 1,
       -(b^2)*projection θ r ^ 2 ≤ F (θ,r)) :
    -(b^2)*normSq ≤ 6/π * ∫ θ in (0:ℝ)..π/6, layer F θ := by
  let G : ℝ × ℝ → ℝ := fun p => -(b^2)*projection p.1 p.2 ^ 2
  have hg : Continuous G := continuous_const.mul (projectionCont.pow 2)
  have hp : (0:ℝ) ≤ π/6 := by positivity
  have k := intervalIntegral.integral_mono_on hp
    ((layerCont hg).intervalIntegrable (μ := volume) _ _)
    ((layerCont hf).intervalIntegrable _ _) (by
      intro θ ht
      exact intervalIntegral.integral_mono_on zero_le_one
        ((slice hg θ).intervalIntegrable _ _) ((slice hf θ).intervalIntegrable _ _) (h θ ht))

  apply le_trans _ (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 6/π))
  simp only [normSq,layer,G,intervalIntegral.integral_const_mul]
  exact le_of_eq (by ring)

theorem polarCorrelation (hc : PolarLaw) (hr : normSq ≤ 21000^2) (hf : Continuous F)
    (h : Alternates F) (hs : avg (fun p => F (chart p)^2) ≤ 8/9) :
    -(943/1000)*21000 ≤ avg (fun p => F (chart p)*raw p) := by
  let a : ℝ := 21000
  let b : ℝ := 943/1000
  let ψ := fun p => a^2*F p^2 + (2*a*b)*(F p*liftU p)
  have hp : Continuous ψ := by
    have := liftContinuous
    unfold ψ
    fun_prop
  have l := sectorLower (circleCont hp) b (by
    intro θ ht r hr'
    unfold ψ
    rw [sixIdentity a b h ht hr']
    nlinarith only [sq_nonneg (a*F (polar θ r 0) + b*projection θ r)])
  rw [← hc ψ hp] at l
  have hf' : Continuous (fun p => F (chart p)) := by unfold chart; fun_prop
  have hu : Continuous raw := by
    rw [show raw = fun p => liftU (chart p) by funext p; exact (liftIdentity p).symm]
    exact liftContinuous.comp (by unfold chart; fun_prop : Continuous chart)
  simp only [ψ, liftIdentity] at l
  rw [avgAdd ((continuous_const (y := a^2)).mul (hf'.pow 2))
    ((continuous_const (y := 2*a*b)).mul (hf'.mul hu)), avgMul, avgMul] at l
  unfold a b at l
  linarith



theorem test_bound (hn : normSq ≤ 21000^2) {F : ℝ × ℝ → ℝ} (h : Test F) :
    2 * F (0,0) ≤ 6000000000319/1000000000000 := by

  have hf := h.cont
  have hg : Continuous (axis F) := by unfold axis; fun_prop
  have hF : Continuous (compCol F) := by unfold compCol; fun_prop
  have ht : Continuous (transverse F) := by unfold transverse; fun_prop
  have c := polarCorrelation polarLaw hn ht h.alt (energy h)
  have b := pure hg (pureFrame h.frame h.alt) (fun t h' => uniformBound (testLists F h t h'))
  have j := joint hg hF (fun _ t _ s => (abs_le.mp (frameValues h.frame t s)).2)
  change -(943/1000)*21000 ≤ avg (fun p => sample (compCol F) p * raw p) at c
  rw [show axis F 1 = F (0,0) by simp [axis]] at b

  have ha : 999000000000000 ≤ A := level_mass
  by_contra! h'
  nlinarith only [b,j,c,mul_lt_mul_of_pos_right h' (by linarith : 0 < A),ha]

theorem ceiling_of_norm (hn : normSq ≤ 21000^2) :
    TrineBounds.projectiveCost ℝ < ((600000000032/100000000000:ℝ) : EReal) := by
  refine lt_of_le_of_lt (dualBridge.trans ?_) (EReal.coe_lt_coe_iff.mpr
    (show (6000000000319:ℝ)/1000000000000 < 600000000032/100000000000 by norm_num))
  apply sSup_le
  rintro _ ⟨F,h,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (test_bound hn h)

end ProjectiveMomentLifting.JointBound.Sector
