import ProjectiveMomentLifting.TrineBounds
import ProjectiveMomentLifting.RealIntegral

noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound
open RealIntegral

set_option maxHeartbeats 1200000

theorem spectral {m : ℕ → ℝ} {S B : ℝ}
    (hm : ∀ n, 0 ≤ m n) (hp : HasSum m S)
    (hs : HasSum (fun n => 3*(1+2*legendre (n+3))*m n) B) (hb : B ≤ 1) :
    S ≤ 8/9 := by
  have h : 9/8 * S ≤ B := by
    apply le_of_tendsto_of_tendsto (hp.mul_left (9/8)) hs
    apply Filter.Eventually.of_forall
    intro s
    apply Finset.sum_le_sum
    intro n _
    have l := (abs_le.mp (legendre_decay (n+3) (by omega))).1
    exact mul_le_mul_of_nonneg_right (by linarith) (hm n)
  linarith

theorem signedLists {a b c x q : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hq : q = 0) (he : a + b - 2*c = x - q) :
    |x| ≤ 4 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem densitySymm (t s : ℝ) : density t (1-s) = density t s := by
  unfold density
  rw [sub_sub_cancel, show 4*(1-s)*s = 4*s*(1-s) by ring]

theorem densityCont : Continuous (fun p : ℝ × ℝ => density p.1 p.2) := by
  unfold density kernel row0 row1 row2 row3 row4 row5 row6
  fun_prop

def layer (F : ℝ × ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..1, F (t,s)
def avg (F : ℝ × ℝ → ℝ) := ∫ t, layer F t ∂arcsine

variable {F G : ℝ × ℝ → ℝ} {g : ℝ → ℝ}

theorem layerCont (h : Continuous F) : Continuous (layer F) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t s => F (t,s)) h continuous_const

theorem slice (h : Continuous F) (t : ℝ) : Continuous (fun s => F (t,s)) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem avgAdd (h : Continuous F) (k : Continuous G) :
    avg (fun p => F p + G p) = avg F + avg G := by
  unfold avg
  rw [← betaAdd (layerCont h) (layerCont k)]
  apply integral_congr_ae
  filter_upwards with t
  exact intervalIntegral.integral_add ((slice h t).intervalIntegrable _ _)
    ((slice k t).intervalIntegrable _ _)

theorem avgMul (a : ℝ) (F : ℝ × ℝ → ℝ) :
    avg (fun p => a * F p) = a * avg F := by
  simp only [avg, layer, intervalIntegral.integral_const_mul, integral_const_mul]

theorem avgMono (h : Continuous F) (k : Continuous G)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, F (t,s) ≤ G (t,s)) :
    avg F ≤ avg G := by
  apply integral_mono_ae (integrable (layerCont h)) (integrable (layerCont k))
  filter_upwards [support] with t ht
  exact intervalIntegral.integral_mono_on zero_le_one ((slice h t).intervalIntegrable _ _)
    ((slice k t).intervalIntegrable _ _) (he t (Ioo_subset_Icc_self ht))

def raw (p : ℝ × ℝ) := p.2 * density p.1 (p.2^2)
def sample (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := F (p.1,p.2^2)
def weighted (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := F p * density p.1 p.2

theorem weightedCont (hf : Continuous F) : Continuous (weighted F) := hf.mul densityCont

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
    (fun s => F (t,s) * density t s) 1
  simpa only [sub_self, sub_zero, densitySymm] using e

theorem joint (hg : Continuous g) (hf : Continuous F)
    (hframe : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
      g t + F (t,s) + F (t,1-s) ≤ 1) :
    (∫ t, g t * H t ∂arcsine) + 4 * avg (fun p => sample F p * raw p) ≤ A := by
  have h1 := weightedCont (F := fun p => g p.1) (by fun_prop)
  have h2 := weightedCont hf
  have h3 := weightedCont (F := fun p => F (p.1,1-p.2)) (by fun_prop)
  have h := avgMono ((h1.add h2).add h3) densityCont (by
    intro t ht s hs
    unfold weighted
    rw [← add_mul, ← add_mul]
    exact mul_le_of_le_one_left (by linarith [density_lower ht hs]) (hframe t ht s hs))
  rw [avgAdd (h1.add h2) h3, avgAdd h1 h2, pairSymm, push hf] at h
  have e : avg (weighted (fun p => g p.1)) = ∫ t, g t * H t ∂arcsine := by
    simp only [avg, layer, weighted, intervalIntegral.integral_const_mul, marginal]
  have d : avg (fun p => density p.1 p.2) = A := by simp only [avg, layer, marginal, mass]
  rw [e, d] at h
  linarith


theorem correlation (hf : Continuous F) (hv : Continuous G)
    (hs : avg (fun p => F p ^ 2) ≤ 8/9)
    (hn : avg (fun p => G p ^ 2) ≤ 151/10000000000) :
    -(943/1000)*(123/1000000) ≤ avg (fun p => F p * G p) := by
  let a : ℝ := 123/1000000
  let b : ℝ := 943/1000
  have h1 := (continuous_const (y := a^2)).mul (hf.pow 2)
  have h2 := (continuous_const (y := b^2)).mul (hv.pow 2)
  have h3 := (continuous_const (y := -(2*a*b))).mul (hf.mul hv)
  have h := avgMono h3 (h1.add h2) (by
    intro t _ u _
    nlinarith only [sq_nonneg (a*F (t,u) + b*G (t,u))])
  rw [avgAdd h1 h2, avgMul, avgMul, avgMul] at h
  unfold a b at h
  linarith

theorem pure (hg : Continuous g)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, g 1 ≤ 1 + g t + g (1-t))
    (hu : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ 4) :
    g 1 * A ≤ A + 2*(∫ t, g t * H t ∂arcsine) + 4*(12473/1501500000) := by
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
        linarith [density_lower ht' hs]
      linarith [mul_le_mul_of_nonneg_right (hp t ht') hn])
  rw [integral_const_mul, betaAdd (hc.add h1) h2, betaAdd hc h1, mass] at h
  have e := reflect (fun t => g (1-t) * H t)
  simp only [sub_sub_cancel] at e
  have k := integral_mono_ae (integrable h3)
    (integrable (h1.add (continuous_const (y := (4:ℝ)*(12473/1501500000))))) (by
      filter_upwards [support] with t ht
      have ht' := Ioo_subset_Icc_self ht
      have b := mul_le_mul (hu t ht') (pointError ht') (abs_nonneg _) (by norm_num)
      rw [← abs_mul, abs_le] at b
      linarith)
  rw [betaAdd h1 continuous_const, integral_const] at k
  simp at k
  linarith

theorem realBound (hg : Continuous g) (hf : Continuous F) (hv : Continuous G)
    (hframe : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, g t + F (t,s) + F (t,1-s) ≤ 1)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, g 1 ≤ 1 + g t + g (1-t))
    (hu : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ 4)
    (hs : avg (fun p => sample F p ^ 2) ≤ 8/9)
    (proj : avg (fun p => sample F p * raw p) = avg (fun p => sample F p * G p))
    (hn : avg (fun p => G p ^ 2) ≤ 151/10000000000) :
    2 * g 1 < 23445009/3906250 := by
  have h := joint hg hf hframe
  rw [proj] at h
  have c := correlation (F := sample F) (by unfold sample; fun_prop) hv hs hn
  have b := pure hg hp hu
  unfold A at h b
  linarith

theorem rounded : (23445009:ℝ)/3906250 < 6001923/1000000 := by norm_num

/-- Polynomial extension in the unsquared transverse coordinate and squared height. -/
def liftU (p : ℝ × ℝ) : ℝ :=
  let u := p.1
  let x := p.2
  u * ((4*u^2)^0 * ((176454)*x^0*(1-u^2)^0) +
    (4*u^2)^1 * ((9838309)*x^0*(1-u^2)^1 + (-6720365)*x^1*(1-u^2)^0) +
    (4*u^2)^2 * ((7068837)*x^0*(1-u^2)^2 + (-20071867)*x^1*(1-u^2)^1 + (7202425)*x^2*(1-u^2)^0) +
    (4*u^2)^3 * ((-115034732)*x^0*(1-u^2)^3 + (391153603)*x^1*(1-u^2)^2 + (-527447604)*x^2*(1-u^2)^1 + (269003357)*x^3*(1-u^2)^0) +
    (4*u^2)^4 * ((201662778)*x^0*(1-u^2)^4 + (-985825954)*x^1*(1-u^2)^3 + (1890029633)*x^2*(1-u^2)^2 + (-1505285344)*x^3*(1-u^2)^1 + (370030626)*x^4*(1-u^2)^0) +
    (4*u^2)^5 * ((-136746376)*x^0*(1-u^2)^5 + (949320424)*x^1*(1-u^2)^4 + (-2293687264)*x^2*(1-u^2)^3 + (2350937752)*x^3*(1-u^2)^2 + (-965423607)*x^4*(1-u^2)^1 + (111952312)*x^5*(1-u^2)^0) +
    (4*u^2)^6 * ((33034830)*x^0*(1-u^2)^6 + (-327855841)*x^1*(1-u^2)^5 + (923902810)*x^2*(1-u^2)^4 + (-1033936409)*x^3*(1-u^2)^3 + (359819433)*x^4*(1-u^2)^2 + (124993655)*x^5*(1-u^2)^1 + (-82091775)*x^6*(1-u^2)^0)) / 1000000

def chart (p : ℝ × ℝ) := (p.2,(1-p.2^2)*p.1)

theorem liftContinuous : Continuous liftU := by unfold liftU; dsimp; fun_prop

set_option maxHeartbeats 4000000 in
theorem liftIdentity (p : ℝ × ℝ) : liftU (chart p) = raw p := by
  unfold liftU chart raw density kernel row0 row1 row2 row3 row4 row5 row6
  dsimp
  ring


def polar (θ r : ℝ) (i : ℕ) : ℝ × ℝ :=
  (√(1-r^2)*|cos (θ+i*(π/6))|, r^2)

def six (f : ℕ → ℝ) := (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) / 6
def alternate (f : ℕ → ℝ) := (f 0 - f 1 + f 2 - f 3 + f 4 - f 5) / 6
def projection (θ r : ℝ) := alternate (fun i => liftU (polar θ r i))

def circle (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := six (fun i => F (polar p.1 p.2 i))

theorem circleCont (h : Continuous F) : Continuous (circle F) := by
  unfold circle six polar
  fun_prop

theorem projectionCont : Continuous (fun p : ℝ × ℝ => projection p.1 p.2) := by
  have h := liftContinuous
  unfold projection alternate polar
  fun_prop

/-- Change of sphere coordinates, independently of the test function. -/
def PolarLaw : Prop := ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ →
  avg (fun p => ψ (chart p)) = 6/π * ∫ θ in (0:ℝ)..π/6, layer (circle ψ) θ

def RadialIdentity : Prop := ∀ θ ∈ Icc (0:ℝ) (π/6),
  (∫ r in (0:ℝ)..1, projection θ r ^ 2) = profile θ

def Alternates (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ Icc (0:ℝ) (π/6), ∀ r ∈ Icc (0:ℝ) 1, ∀ i : ℕ,
    F (polar θ r (i+1)) = - F (polar θ r i)

theorem sixIdentity (a b : ℝ) (h : Alternates F)
    {θ r : ℝ} (ht : θ ∈ Icc (0:ℝ) (π/6)) (hr : r ∈ Icc (0:ℝ) 1) :
    circle (fun p => a^2*F p^2 + (2*a*b)*(F p*liftU p)) (θ,r) =
      a^2*F (polar θ r 0)^2 + (2*a*b)*(F (polar θ r 0)*projection θ r) := by
  simp only [circle, six, projection, alternate]
  rw [h θ ht r hr 4, h θ ht r hr 3, h θ ht r hr 2, h θ ht r hr 1, h θ ht r hr 0]
  ring

theorem sectorLower (hf : Continuous F) (b : ℝ)
    (h : ∀ θ ∈ Icc (0:ℝ) (π/6), ∀ r ∈ Icc (0:ℝ) 1,
       -(b^2)*projection θ r ^ 2 ≤ F (θ,r)) (hr : RadialIdentity) :
    -(b^2)*(151/10000000000) ≤ 6/π * ∫ θ in (0:ℝ)..π/6, layer F θ := by
  let G : ℝ × ℝ → ℝ := fun p => -(b^2)*projection p.1 p.2 ^ 2
  have hg : Continuous G := continuous_const.mul (projectionCont.pow 2)
  have hp : (0:ℝ) ≤ π/6 := by positivity
  have k := intervalIntegral.integral_mono_on hp
    ((layerCont hg).intervalIntegrable (μ := volume) _ _)
    ((layerCont hf).intervalIntegrable _ _) (by
      intro θ ht
      exact intervalIntegral.integral_mono_on zero_le_one
        ((slice hg θ).intervalIntegrable _ _) ((slice hf θ).intervalIntegrable _ _) (h θ ht))
  have e : (∫ θ in (0:ℝ)..π/6, layer G θ) = -(b^2) * sectorValue := by
    rw [← sectorIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp]
    intro θ ht
    unfold layer G
    rw [intervalIntegral.integral_const_mul, hr θ ht]
  rw [e] at k
  apply le_trans _ (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 6/π))
  linarith only [mul_le_mul_of_nonneg_left sectorBound.le (sq_nonneg b)]

theorem polarCorrelation (hc : PolarLaw) (hr : RadialIdentity) (hf : Continuous F)
    (h : Alternates F) (hs : avg (fun p => F (chart p)^2) ≤ 8/9) :
    -(943/1000)*(123/1000000) ≤ avg (fun p => F (chart p)*raw p) := by
  let a : ℝ := 123/1000000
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
    nlinarith only [sq_nonneg (a*F (polar θ r 0) + b*projection θ r)]) hr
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


def dirWeight (u : ℝ) := 3/2*(1-u^2) + 6*u*√(1-u^2)
def edgeWeight (u : ℝ) := 3*u*(u+√(1-u^2))
def quadWeight (u : ℝ) := (15*u^2-3)/2

theorem weightIdentity (u : ℝ) : dirWeight u - 2*edgeWeight u = -quadWeight u := by
  unfold dirWeight edgeWeight quadWeight
  ring

def ListData (x : ℝ) : Prop := ∃ L : ℝ → ℝ, Continuous L ∧
  |x + 2*L 0| ≤ 1 ∧
  |∫ u in (0:ℝ)..1, dirWeight u * L u| ≤ 1 ∧
  |L 0 + (∫ u in (0:ℝ)..1, edgeWeight u * L u)| ≤ 1 ∧
  (∫ u in (0:ℝ)..1, quadWeight u * L u) = 0

theorem uniformBound {x : ℝ} (h : ListData x) : |x| ≤ 4 := by
  obtain ⟨L, hc, ha, hb, hd, he⟩ := h
  apply signedLists ha hb hd he
  have hq : Continuous (fun u => quadWeight u * L u) := by unfold quadWeight; fun_prop
  have hh : Continuous (fun u => 2 * (edgeWeight u * L u)) := by unfold edgeWeight; fun_prop
  have e : (∫ u in (0:ℝ)..1, dirWeight u * L u) =
      2*(∫ u in (0:ℝ)..1, edgeWeight u * L u) - ∫ u in (0:ℝ)..1, quadWeight u * L u := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hh.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro u _
    unfold dirWeight edgeWeight quadWeight
    ring
  linarith

abbrev Vec := ℝ × ℝ × ℝ
def dot (x y : Vec) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def orthogonal (x y z : Vec) : Prop :=
  dot x x = 1 ∧ dot y y = 1 ∧ dot z z = 1 ∧ dot x y = 0 ∧ dot y z = 0 ∧ dot z x = 0

def first (t : ℝ) : Vec := (√t, 0, √(1-t))
def second (t s : ℝ) : Vec := (√(1-s)*√(1-t), √s, -(√(1-s)*√t))
def third (t s : ℝ) : Vec := (-(√s*√(1-t)), √(1-s), √s*√t)

theorem frame {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    orthogonal (first t) (second t s) (third t s) := by
  have et := Real.sq_sqrt ht.1
  have ft := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have es := Real.sq_sqrt hs.1
  have fs := Real.sq_sqrt (sub_nonneg.mpr hs.2)
  simp only [orthogonal, first, second, third, dot]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals ring_nf
  all_goals simp only [et, ft, es, fs]
  all_goals ring

def value (φ : ℝ × ℝ → ℝ) (x : Vec) := φ (x.2.1^2,x.2.2^2)
def axis (φ : ℝ × ℝ → ℝ) (t : ℝ) := φ (0,1-t)
def compCol (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := φ (p.2,(1-p.2)*p.1)
def transverse (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := φ (p.1^2,p.2)

def FrameBound (φ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z, orthogonal x y z → |value φ x + value φ y + value φ z| ≤ 1

theorem frameValues (h : FrameBound F) {t s : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    |axis F t + compCol F (t,s) + compCol F (t,1-s)| ≤ 1 := by
  simpa only [axis, compCol, value, first, second, third, mul_pow, neg_sq,
    Real.sq_sqrt ht.1, Real.sq_sqrt hs.1, Real.sq_sqrt (sub_nonneg.mpr ht.2),
    Real.sq_sqrt (sub_nonneg.mpr hs.2), sub_sub_cancel, zero_pow (by decide : 2 ≠ 0)]
    using h _ _ _ (frame ht hs)

theorem perpendicular (h : Alternates (transverse F)) : F (1,0) = -F (0,0) := by
  have e := h 0 ⟨le_rfl, by positivity⟩ 0 ⟨le_rfl, zero_le_one⟩
  have hh : transverse F (polar 0 0 3) = -transverse F (polar 0 0 0) := by
    rw [e 2, e 1, e 0, neg_neg]
  have h3 : (3:ℝ)*(π/6) = π/2 := by ring
  norm_num [transverse, polar, h3] at hh
  change F (0,0) = -F (1,0) at hh
  linarith

theorem pureFrame (hf : FrameBound F) (ha : Alternates (transverse F))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : axis F 1 ≤ 1 + axis F t + axis F (1-t) := by
  have h := (abs_le.mp (frameValues hf ht (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩))).1
  simp only [axis, compCol, sub_zero, one_mul, sub_self, zero_mul, sub_sub_cancel,
    perpendicular ha] at h ⊢
  linarith


def Spectrum (φ : ℝ × ℝ → ℝ) : Prop :=
  ∃ m : ℕ → ℝ, ∃ B : ℝ, (∀ n, 0 ≤ m n) ∧
    HasSum m (avg (fun p => transverse φ (chart p)^2)) ∧
    HasSum (fun n => 3*(1+2*legendre (n+3))*m n) B ∧ B ≤ 1

structure Test (φ : ℝ × ℝ → ℝ) : Prop where
  cont : Continuous φ
  frame : FrameBound φ
  alt : Alternates (transverse φ)

theorem testBound (hc : PolarLaw) (hr : RadialIdentity) (h : Test F)
    (hs : Spectrum F) (hl : ∀ t ∈ Icc (0:ℝ) 1, ListData (axis F t)) :
    2 * F (0,0) < 23445009/3906250 := by
  obtain ⟨m,B,hm,hp,hb,hu⟩ := hs
  have hf := h.cont
  have hg : Continuous (axis F) := by unfold axis; fun_prop
  have hF : Continuous (compCol F) := by unfold compCol; fun_prop
  have ht : Continuous (transverse F) := by unfold transverse; fun_prop
  have c := polarCorrelation hc hr ht h.alt (spectral hm hp hb hu)
  have b := pure hg (pureFrame h.frame h.alt) (fun t h' => uniformBound (hl t h'))
  have j := joint hg hF (fun _ t _ s => (abs_le.mp (frameValues h.frame t s)).2)
  change -(943/1000)*(123/1000000) ≤ avg (fun p => sample (compCol F) p * raw p) at c
  rw [show axis F 1 = F (0,0) by simp [axis]] at b
  unfold A at b j
  linarith

def dualCost : EReal :=
  sSup {c : EReal | ∃ φ : ℝ × ℝ → ℝ, Test φ ∧ c = ((2 * φ (0,0) : ℝ) : EReal)}

theorem dualBound (hc : PolarLaw) (hr : RadialIdentity)
    (hs : ∀ φ, Test φ → Spectrum φ)
    (hl : ∀ φ, Test φ → ∀ t ∈ Icc (0:ℝ) 1, ListData (axis φ t)) :
    dualCost ≤ ((23445009/3906250:ℝ) : EReal) := by
  apply sSup_le
  rintro _ ⟨φ,h,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (testBound hc hr h (hs φ h) (hl φ h)).le

theorem projectiveBound (hc : PolarLaw) (hr : RadialIdentity)
    (hs : ∀ φ, Test φ → Spectrum φ)
    (hl : ∀ φ, Test φ → ∀ t ∈ Icc (0:ℝ) 1, ListData (axis φ t))
    (hd : TrineBounds.projectiveCost ℝ ≤ dualCost) :
    TrineBounds.projectiveCost ℝ < ((6001923/1000000:ℝ) : EReal) :=
  lt_of_le_of_lt (hd.trans (dualBound hc hr hs hl)) (EReal.coe_lt_coe_iff.mpr rounded)


def radialCoeff (y : ℝ) : ℕ → ℝ
  | 0 => ((176454)*y^1 + (39353236)*y^3 + (73748156)*y^5 + (-7588425632)*y^7 + (73825441104)*y^9 + (-368617642240)*y^11 + (1152568358656)*y^13 + (-2418649556992)*y^15 + (3481568516608)*y^17 + (-3406354718720)*y^19 + (2169688244224)*y^21 + (-811863982080)*y^23 + (135310663680)*y^25)/1000000
  | 1 => ((-66234696)*y^3 + (-468646184)*y^5 + (48120257360)*y^7 + (-597740869824)*y^9 + (3597340488640)*y^11 + (-12903838466048)*y^13 + (29730030651904)*y^15 + (-45169939836928)*y^17 + (45058271830016)*y^19 + (-28411370065920)*y^21 + (10273401327616)*y^23 + (-1623727964160)*y^25)/1000000
  | 2 => ((26881460)*y^3 + (831286700)*y^5 + (-132586864944)*y^7 + (2170313300960)*y^9 + (-15773868740032)*y^11 + (64533456035328)*y^13 + (-162571457881600)*y^15 + (261077623314432)*y^17 + (-267375707766784)*y^19 + (168565153136640)*y^21 + (-59424391786496)*y^23 + (8930503802880)*y^25)/1000000
  | 3 => ((-551627472)*y^5 + (202139521840)*y^7 + (-4565706375744)*y^9 + (40603567155072)*y^11 + (-189813680557056)*y^13 + (523838280557056)*y^15 + (-892996384972800)*y^17 + (945042669670400)*y^19 + (-600357591470080)*y^21 + (207816920903680)*y^23 + (-29768346009600)*y^25)/1000000
  | 4 => ((115238800)*y^5 + (-178273564976)*y^7 + (6025347291472)*y^9 + (-67502080594048)*y^11 + (363533261679616)*y^13 + (-1107220951801344)*y^15 + (2018125630811136)*y^17 + (-2221946443714560)*y^19 + (1431666812067840)*y^21 + (-489493205667840)*y^23 + (66978778521600)*y^25)/1000000
  | 5 => ((85405291200)*y^7 + (-5063885685632)*y^9 + (75288929430208)*y^11 + (-473037422006272)*y^13 + (1612674953485824)*y^15 + (-3177772104167424)*y^17 + (3667723606917120)*y^19 + (-2410920547688448)*y^21 + (818237342883840)*y^23 + (-107166045634560)*y^25)/1000000
  | 6 => ((-17216214848)*y^7 + (2627383466496)*y^9 + (-56722673563840)*y^11 + (421321151344128)*y^13 + (-1649389406138880)*y^15 + (3573825403459584)*y^17 + (-4363700271071232)*y^19 + (2942389653504000)*y^21 + (-995499816148992)*y^23 + (125027053240320)*y^25)/1000000
  | 7 => ((-764264409088)*y^9 + (28312326871552)*y^11 + (-249171639446528)*y^13 + (1179216038438400)*y^15 + (-2887680187822080)*y^17 + (3773220059701248)*y^19 + (-2624050079539200)*y^21 + (888333770514432)*y^23 + (-107166045634560)*y^25)/1000000
  | 8 => ((94727840256)*y^9 + (-8882073848832)*y^11 + (87265718748416)*y^13 + (-570691625488896)*y^15 + (1658196717304320)*y^17 + (-2354233280102400)*y^19 + (1698078726881280)*y^21 + (-577113740206080)*y^23 + (66978778521600)*y^25)/1000000
  | 9 => ((1561789611008)*y^11 + (-9419640702976)*y^13 + (171951393193984)*y^15 + (-656028200329216)*y^17 + (1033696416604160)*y^19 + (-777965534679040)*y^21 + (266230610595840)*y^23 + (-29768346009600)*y^25)/1000000
  | 10 => ((-114639167488)*y^11 + (-5653148550144)*y^13 + (-24994402189312)*y^15 + (167961627099136)*y^17 + (-303096219238400)*y^19 + (239608330420224)*y^21 + (-82789867663360)*y^23 + (8930503802880)*y^25)/1000000
  | 11 => ((2529461473280)*y^13 + (-636177281024)*y^15 + (-24495573774336)*y^17 + (53252255420416)*y^19 + (-44557546721280)*y^21 + (15583736754176)*y^23 + (-1623727964160)*y^25)/1000000
  | 12 => ((-336247910400)*y^13 + (511974010880)*y^15 + (1473820397568)*y^17 + (-4235003531264)*y^19 + (3784305909760)*y^21 + (-1342897524736)*y^23 + (135310663680)*y^25)/1000000
  | _ => 0

set_option maxHeartbeats 12000000 in
theorem radialExpansion (y r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    liftU (√(1-r^2)*y,r^2) = √(1-r^2) *
      ∑ k ∈ Finset.range 13, radialCoeff y k * r^(2*k) := by
  have he := Real.sq_sqrt (show 0 ≤ 1-r^2 by nlinarith [hr.1,hr.2])
  simp only [liftU, mul_pow, he, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.sum_empty, radialCoeff]
  ring


def projectedCoeff (θ : ℝ) (k : ℕ) :=
  alternate (fun i => radialCoeff |cos (θ+i*(π/6))| k)

theorem expansion (θ r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    projection θ r = √(1-r^2) *
      ∑ k ∈ Finset.range 13, projectedCoeff θ k * r^(2*k) := by
  unfold projection projectedCoeff alternate polar
  simp only [radialExpansion _ _ hr, div_mul_eq_mul_div, add_mul, sub_mul,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

def gram (θ : ℝ) :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
    (projectedCoeff θ i * projectedCoeff θ j) *
    (2 / ((2*((i+j:ℕ):ℝ)+1)*(2*((i+j:ℕ):ℝ)+3)))

theorem radialGram (θ : ℝ) :
    (∫ r in (0:ℝ)..1, projection θ r ^ 2) = gram θ := by
  let a := projectedCoeff θ
  let term := fun (i j : ℕ) (r : ℝ) => a i * a j * ((1-r^2)*r^(2*(i+j)))
  have e : ∀ r ∈ Icc (0:ℝ) 1, projection θ r ^ 2 =
      ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13, term i j r := by
    intro r hr
    rw [expansion θ r hr, mul_pow, Real.sq_sqrt (by nlinarith [hr.1, hr.2]),
      pow_two (∑ k ∈ Finset.range 13, projectedCoeff θ k * r^(2*k)),
      Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold term a
    rw [Nat.mul_add, pow_add]
    ring
  have ht : ∀ i j, Continuous (term i j) := by intros; unfold term; fun_prop
  calc
    _ = ∫ r in (0:ℝ)..1, ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13, term i j r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact e
    _ = gram θ := by
      rw [intervalIntegral.integral_finset_sum (by
        intro i _
        exact (continuous_finset_sum _ (fun j _ => ht i j)).intervalIntegrable _ _)]
      unfold gram
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finset_sum (fun j _ => (ht i j).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro j _
      unfold term
      rw [intervalIntegral.integral_const_mul, radial]

theorem finiteBound (hc : PolarLaw)
    (hg : ∀ θ ∈ Icc (0:ℝ) (π/6), gram θ = profile θ)
    (hs : ∀ φ, Test φ → Spectrum φ)
    (hl : ∀ φ, Test φ → ∀ t ∈ Icc (0:ℝ) 1, ListData (axis φ t))
    (hd : TrineBounds.projectiveCost ℝ ≤ dualCost) :
    TrineBounds.projectiveCost ℝ < ((6001923/1000000:ℝ) : EReal) :=
  projectiveBound hc (fun θ ht => (radialGram θ).trans (hg θ ht)) hs hl hd


theorem sectorSigns {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) (π/6)) (f : ℝ → ℝ) :
    alternate (fun i => f |cos (θ+i*(π/6))|) =
      (f (cos θ) - f ((√3*cos θ-sin θ)/2) + f ((cos θ-√3*sin θ)/2) -
        f (sin θ) + f ((cos θ+√3*sin θ)/2) - f ((√3*cos θ+sin θ)/2))/6 := by
  have hp := pi_pos
  have h : ∀ x : ℝ, -(π/2) ≤ x → x ≤ π/2 → |cos x| = cos x := by
    intro x hx hy
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨hx,hy⟩)
  have k : ∀ x : ℝ, π/2 ≤ x → x ≤ π → |cos x| = cos (x-π) := by
    intro x hx hy
    have e := h (x-π) (by linarith) (by linarith)
    rw [Real.cos_sub_pi, abs_neg] at e
    rw [Real.cos_sub_pi]
    exact e
  obtain ⟨hl,hu⟩ := ht
  unfold alternate
  push_cast
  rw [h (θ+0*(π/6)) (by linarith) (by linarith), h (θ+1*(π/6)) (by linarith) (by linarith),
    h (θ+2*(π/6)) (by linarith) (by linarith), k (θ+3*(π/6)) (by linarith) (by linarith),
    k (θ+4*(π/6)) (by linarith) (by linarith), k (θ+5*(π/6)) (by linarith) (by linarith)]
  rw [zero_mul, add_zero, one_mul, show 2*(π/6) = π/3 by ring,
    show θ+3*(π/6)-π = θ-π/2 by ring,
    show θ+4*(π/6)-π = θ-π/3 by ring,
    show θ+5*(π/6)-π = θ-π/6 by ring]
  simp only [cos_add, cos_sub, cos_pi_div_two, sin_pi_div_two, cos_pi_div_three,
    sin_pi_div_three, cos_pi_div_six, sin_pi_div_six]
  ring_nf


theorem coeffAngles {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) (π/6)) (k : ℕ) :
    projectedCoeff θ k =
    (radialCoeff (cos θ) k - radialCoeff ((√3*cos θ-sin θ)/2) k +
      radialCoeff ((cos θ-√3*sin θ)/2) k - radialCoeff (sin θ) k +
      radialCoeff ((cos θ+√3*sin θ)/2) k - radialCoeff ((√3*cos θ+sin θ)/2) k)/6 :=
  sectorSigns ht (fun y => radialCoeff y k)

end ProjectiveMomentLifting.JointBound
