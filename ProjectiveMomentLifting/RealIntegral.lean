import ProjectiveMomentLifting.Beta
import Mathlib.Data.Nat.Choose.Central

noncomputable section
open ProjectiveMomentLifting MeasureTheory Set Real
namespace ProjectiveMomentLifting.RealIntegral

set_option maxHeartbeats 4000000

def arcsine := Beta.law (1/2) (1/2)

theorem support : ∀ᵐ t ∂arcsine, t ∈ Ioo (0 : ℝ) 1 := Beta.support _ _

instance arcsineProb : IsProbabilityMeasure arcsine :=
  Beta.probability (by norm_num) (by norm_num)

theorem integrable {f : ℝ → ℝ} (hf : Continuous f) : Integrable f arcsine := by
  obtain ⟨C,h⟩ := isCompact_Icc (a := (0:ℝ)) (b := 1) |>.exists_bound_of_continuousOn hf.continuousOn
  apply Beta.bounded_integrable (by norm_num) (by norm_num) hf.measurable (C := C)
  intro t ht
  simpa only [Real.norm_eq_abs] using h t (Ioo_subset_Icc_self ht)

theorem reflect (f : ℝ → ℝ) :
    (∫ t, f (1-t) ∂arcsine) = ∫ t, f t ∂arcsine := by
  unfold arcsine
  rw [Beta.integral_law (by norm_num) (by norm_num), Beta.integral_law (by norm_num) (by norm_num)]
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => Beta.weight (1/2) (1/2) t * f t) 1
  rw [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set (f := fun t => Beta.weight (1/2) (1/2) t * f t) Ioo_ae_eq_Ioc] at e
  simp only [Beta.weight, sub_sub_cancel] at e ⊢
  simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using congrArg
    (fun x : ℝ => (Beta.Z (1/2) (1/2))⁻¹ * x) e

def moment : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, a => a / (a+1/2) * moment n (a+1)

theorem moment_eq (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∫ t, t^n ∂Beta.law a (1/2)) = moment n a := by
  induction n generalizing a with
  | zero => simpa only [pow_zero, moment] using Beta.mass ha (show (0:ℝ) < 1/2 by norm_num)
  | succ n ih =>
    have h := Beta.tilt_left ha (show (0:ℝ) < 1/2 by norm_num) (fun t => t^n)
    rw [ih _ (by linarith)] at h
    simp_rw [pow_succ', moment, ← h.symm]
    have hp : a+1/2 ≠ 0 := by linarith
    field_simp
    ring

theorem betaPower (n : ℕ) : (∫ t, t^n ∂arcsine) = moment n (1/2) :=
  moment_eq n _ (by norm_num)

def legendre (j : ℕ) : ℝ := (-1:ℝ)^j * (j.centralBinom : ℝ) / 4^j

theorem legendre_step (j : ℕ) :
    legendre (j+1) = -legendre j * (2*j+1)/(2*j+2) := by
  have h := Nat.succ_mul_centralBinom_succ j
  have e : ((j:ℝ)+1) * ((j+1).centralBinom : ℝ) =
      2 * (2*j+1) * (j.centralBinom : ℝ) := by exact_mod_cast h
  unfold legendre
  rw [pow_succ, pow_succ]
  field_simp
  nlinarith [congrArg (fun x : ℝ => (-1:ℝ)^j * 4^j * x) e]

theorem legendre_decay (j : ℕ) (hj : 3 ≤ j) : |legendre j| ≤ 5/16 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h : Nat.centralBinom 3 = 20 := by decide
    norm_num [legendre, h, abs_of_nonneg]
  | succ n _ ih =>
    rw [legendre_step, abs_div, abs_mul, abs_neg, abs_of_pos (show (0:ℝ) < 2*n+1 by positivity),
      abs_of_pos (show (0:ℝ) < 2*n+2 by positivity), div_le_iff₀ (by positivity)]
    nlinarith

theorem radial (k : ℕ) :
    (∫ r in (0:ℝ)..1, (1-r^2)*r^(2*k)) =
      2 / ((2*(k:ℝ)+1)*(2*k+3)) := by
  simp_rw [sub_mul, one_mul, ← pow_add]
  rw [intervalIntegral.integral_sub, integral_pow, integral_pow]
  · simp only [one_pow, zero_pow (Nat.succ_ne_zero _), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring_nf
    simp
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def row0 (t : ℝ) : ℝ := (176454)*t^0
def row1 (t : ℝ) : ℝ := (9838309)*t^0 + (-6720365)*t^1
def row2 (t : ℝ) : ℝ := (7068837)*t^0 + (-20071867)*t^1 + (7202425)*t^2
def row3 (t : ℝ) : ℝ := (-115034732)*t^0 + (391153603)*t^1 + (-527447604)*t^2 + (269003357)*t^3
def row4 (t : ℝ) : ℝ := (201662778)*t^0 + (-985825954)*t^1 + (1890029633)*t^2 + (-1505285344)*t^3 + (370030626)*t^4
def row5 (t : ℝ) : ℝ := (-136746376)*t^0 + (949320424)*t^1 + (-2293687264)*t^2 + (2350937752)*t^3 + (-965423607)*t^4 + (111952312)*t^5
def row6 (t : ℝ) : ℝ := (33034830)*t^0 + (-327855841)*t^1 + (923902810)*t^2 + (-1033936409)*t^3 + (359819433)*t^4 + (124993655)*t^5 + (-82091775)*t^6

def kernel (z t : ℝ) : ℝ :=
  (row0 t * z^0 + row1 t * z^1 + row2 t * z^2 + row3 t * z^3 + row4 t * z^4 + row5 t * z^5 + row6 t * z^6) / 1000000

def density (t s : ℝ) := kernel (4*s*(1-s)) t

def band0 (t : ℝ) : ℝ :=
  176354*t^0*(1-t)^6 + 1058124*t^1*(1-t)^5 + 2645310*t^2*(1-t)^4 + 3527080*t^3*(1-t)^3 + 2645310*t^4*(1-t)^2 + 1058124*t^5*(1-t)^1 + 176354*t^6*(1-t)^0
def band1 (t : ℝ) : ℝ :=
  10896433*t^0*(1-t)^6 + 58658233*t^1*(1-t)^5 + 129844670*t^2*(1-t)^4 + 150725010*t^3*(1-t)^3 + 96242845*t^4*(1-t)^2 + 31776773*t^5*(1-t)^1 + 4176068*t^6*(1-t)^0
def band2 (t : ℝ) : ℝ :=
  58905692*t^0*(1-t)^6 + 299760460*t^1*(1-t)^5 + 622419345*t^2*(1-t)^4 + 670186620*t^3*(1-t)^3 + 390063010*t^4*(1-t)^2 + 113875392*t^5*(1-t)^1 + 12434425*t^6*(1-t)^0
def band3 (t : ℝ) : ℝ :=
  15150786*t^0*(1-t)^6 + 334567201*t^1*(1-t)^5 + 946936311*t^2*(1-t)^4 + 1014092311*t^3*(1-t)^3 + 479069287*t^4*(1-t)^2 + 121675596*t^5*(1-t)^1 + 29178724*t^6*(1-t)^0
def band4 (t : ℝ) : ℝ :=
  4*t^0*(1-t)^6 + 27*t^1*(1-t)^5 + 350901446*t^2*(1-t)^4 + 705330321*t^3*(1-t)^3 + 380613123*t^4*(1-t)^2 + 48840956*t^5*(1-t)^1 + 22656731*t^6*(1-t)^0
def band5 (t : ℝ) : ℝ :=
  1*t^0*(1-t)^6 + 37240038*t^1*(1-t)^5 + 119039065*t^2*(1-t)^4 + 251133035*t^3*(1-t)^3 + 186202725*t^4*(1-t)^2 + 20914733*t^5*(1-t)^1 + 4046015*t^6*(1-t)^0
def band6 (t : ℝ) : ℝ :=
  0*t^0*(1-t)^6 + 0*t^1*(1-t)^5 + 0*t^2*(1-t)^4 + 80719356*t^3*(1-t)^3 + 6584520*t^4*(1-t)^2 + 7956939*t^5*(1-t)^1 + 0*t^6*(1-t)^0

theorem bernstein (z t : ℝ) : kernel z t = 1/10000 +
    (band0 t*z^0*(1-z)^6 + band1 t*z^1*(1-z)^5 + band2 t*z^2*(1-z)^4 + band3 t*z^3*(1-z)^3 + band4 t*z^4*(1-z)^2 + band5 t*z^5*(1-z)^1 + band6 t*z^6*(1-z)^0) / 1000000 := by
  unfold kernel band0 row0 band1 row1 band2 row2 band3 row3 band4 row4 band5 row5 band6 row6
  ring

theorem kernel_lower {z t : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    1/10000 ≤ kernel z t := by
  rw [bernstein]
  have hz0 := hz.1
  have ht0 := ht.1
  have hz1 := sub_nonneg.mpr hz.2
  have ht1 := sub_nonneg.mpr ht.2
  apply le_add_of_nonneg_right
  unfold band0 band1 band2 band3 band4 band5 band6
  positivity

theorem density_lower {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    1/10000 ≤ density t s := by
  apply kernel_lower _ ht
  exact ⟨mul_nonneg (by exact mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr hs.2), by nlinarith [sq_nonneg (2*s-1)]⟩

private theorem uniform0 :
    (∫ s in (0:ℝ)..1, (4*s*(1-s))^0) = 1/1 := by
  have e : ∀ s : ℝ, (4*s*(1-s))^0 =
      (1) * s^0 := by intro s; ring
  simp_rw [e]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private theorem uniform1 :
    (∫ s in (0:ℝ)..1, (4*s*(1-s))^1) = 4/6 := by
  have e : ∀ s : ℝ, (4*s*(1-s))^1 =
      (4) * s^1 + (-4) * s^2 := by intro s; ring
  simp_rw [e]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private theorem uniform2 :
    (∫ s in (0:ℝ)..1, (4*s*(1-s))^2) = 16/30 := by
  have e : ∀ s : ℝ, (4*s*(1-s))^2 =
      (16) * s^2 + (-32) * s^3 + (16) * s^4 := by intro s; ring
  simp_rw [e]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private theorem uniform3 :
    (∫ s in (0:ℝ)..1, (4*s*(1-s))^3) = 64/140 := by
  have e : ∀ s : ℝ, (4*s*(1-s))^3 =
      (64) * s^3 + (-192) * s^4 + (192) * s^5 + (-64) * s^6 := by intro s; ring
  simp_rw [e]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private theorem uniform4 :
    (∫ s in (0:ℝ)..1, (4*s*(1-s))^4) = 256/630 := by
  have e : ∀ s : ℝ, (4*s*(1-s))^4 =
      (256) * s^4 + (-1024) * s^5 + (1536) * s^6 + (-1024) * s^7 + (256) * s^8 := by intro s; ring
  simp_rw [e]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private theorem uniform5 :
    (∫ s in (0:ℝ)..1, (4*s*(1-s))^5) = 1024/2772 := by
  have e : ∀ s : ℝ, (4*s*(1-s))^5 =
      (1024) * s^5 + (-5120) * s^6 + (10240) * s^7 + (-10240) * s^8 + (5120) * s^9 + (-1024) * s^10 := by intro s; ring
  simp_rw [e]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private theorem uniform6 :
    (∫ s in (0:ℝ)..1, (4*s*(1-s))^6) = 4096/12012 := by
  have e : ∀ s : ℝ, (4*s*(1-s))^6 =
      (4096) * s^6 + (-24576) * s^7 + (61440) * s^8 + (-81920) * s^9 + (61440) * s^10 + (-24576) * s^11 + (4096) * s^12 := by intro s; ring
  simp_rw [e]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

def H (t : ℝ) := ((27610109116)*t^0 + (86883774802)*t^1 + (-68876512296)*t^2 + (1224915141808)*t^3 + (-3764781751296)*t^4 + (3782789012480)*t^5 + (-1260929664000)*t^6) / 45045000000

theorem continuousH : Continuous H := by unfold H; fun_prop

private theorem intAdd {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ s in (0:ℝ)..1, f s + g s) = (∫ s in (0:ℝ)..1, f s) + ∫ s in (0:ℝ)..1, g s :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem betaAdd {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t, f t + g t ∂arcsine) = (∫ t, f t ∂arcsine) + ∫ t, g t ∂arcsine :=
  integral_add (integrable hf) (integrable hg)

theorem marginal (t : ℝ) : (∫ s in (0:ℝ)..1, density t s) = H t := by
  unfold density kernel
  rw [intervalIntegral.integral_div]
  simp (disch := fun_prop) only
    [intAdd, intervalIntegral.integral_const_mul,
      uniform0, uniform1, uniform2, uniform3, uniform4, uniform5, uniform6]
  unfold H row0 row1 row2 row3 row4 row5 row6
  ring

def A : ℝ := 22524754633/22522500000

theorem mass : (∫ t, H t ∂arcsine) = A := by
  unfold H A
  rw [integral_div]
  simp (disch := fun_prop) only [betaAdd, integral_const_mul, betaPower]
  norm_num [moment]

theorem A_gt : 1 < A := by norm_num [A]

theorem pointError {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |H t - H (1-t)| ≤ 12473/1501500000 := by
  have e : H t - H (1-t) = ((-1498)*t^0 + (23652)*t^1 + (-82448)*t^2 + (123232)*t^3 + (-102400)*t^4 + (40960)*t^5) / 45045000000 := by
    unfold H
    ring
  rw [e, abs_le]
  have h0 := ht.1
  have h1 := ht.2
  have lo2 : 0 ≤ t^2 := by positivity
  have hi2 : t^2 ≤ 1 := pow_le_one₀ h0 h1
  have lo3 : 0 ≤ t^3 := by positivity
  have hi3 : t^3 ≤ 1 := pow_le_one₀ h0 h1
  have lo4 : 0 ≤ t^4 := by positivity
  have hi4 : t^4 ≤ 1 := pow_le_one₀ h0 h1
  have lo5 : 0 ≤ t^5 := by positivity
  have hi5 : t^5 ≤ 1 := pow_le_one₀ h0 h1
  constructor <;> linarith

theorem errorBound :
    (∫ t, |H t - H (1-t)| ∂arcsine) ≤ 12473/1501500000 := by
  have hc := continuousH
  have h := integral_mono_ae (μ := arcsine)
    (integrable (f := fun t => |H t - H (1-t)|) (by fun_prop))
    (integrable_const ((12473:ℝ)/1501500000)) (by
      filter_upwards [support] with t ht
      exact pointError (Ioo_subset_Icc_self ht))
  simpa using h


def sineMoment (n : ℕ) := ∫ x in (0:ℝ)..π/6, sin x ^ (2*n)

theorem sineZero : sineMoment 0 = π/6 := by
  simp [sineMoment, intervalIntegral.integral_const]

theorem sineStep (n : ℕ) : sineMoment (n+1) =
    ((2*(n:ℝ)+1)*sineMoment n - (1/2:ℝ)^(2*n+1)*(√3/2))/(2*n+2) := by
  have h : ∀ x : ℝ, HasDerivAt (fun y => sin y ^ (2*n+1) * cos y)
      ((2*(n:ℝ)+1)*sin x^(2*n) - (2*n+2)*sin x^(2*(n+1))) x := by
    intro x
    convert ((hasDerivAt_sin x).pow (2*n+1)).mul (hasDerivAt_cos x) using 1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, pow_add]
    nlinarith only [congrArg (fun z : ℝ => (2*(n:ℝ)+1)*sin x^(2*n)*z)
      (sin_sq_add_cos_sq x)]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π/6)
    (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sin_pi_div_six, cos_pi_div_six, sin_zero,
    zero_pow (Nat.succ_ne_zero _), zero_mul] at e
  rw [eq_div_iff (by positivity)]
  unfold sineMoment
  linarith

theorem mixedMoment (n : ℕ) :
    (∫ x in (0:ℝ)..π/6, sin x ^ (2*n+1) * cos x) =
    (1/2:ℝ)^(2*n+2) / (2*n+2) := by
  have h : ∀ x : ℝ, HasDerivAt (fun y => sin y ^ (2*n+2))
      ((2*(n:ℝ)+2)*(sin x ^ (2*n+1) * cos x)) x := by
    intro x
    convert (hasDerivAt_sin x).pow (2*n+2) using 1
    push_cast
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π/6)
    (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul, sin_pi_div_six, sin_zero,
    zero_pow (by omega : 2*n+2 ≠ 0), sub_zero] at e
  rw [eq_div_iff (by positivity), mul_comm]
  exact e

theorem rootBracket : 1732050807568877/1000000000000000 < √3 ∧
    √3 < 1732050807568878/1000000000000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num

theorem sineBracket (n : ℕ) :
    0 ≤ sineMoment n ∧ sineMoment n ≤ π/6*(1/2:ℝ)^(2*n) := by
  have hp := pi_pos
  constructor
  · apply intervalIntegral.integral_nonneg (by positivity)
    intro x hx
    exact pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])) _
  · have h := intervalIntegral.integral_mono_on (a := 0) (b := π/6) (μ := volume)
      (f := fun x => sin x ^ (2*n)) (g := fun _ => (1/2:ℝ)^(2*n))
      (by positivity) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _) (by
        intro x hx
        apply pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2]))
        rw [← sin_pi_div_six]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) (by linarith) hx.2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h


theorem sinePos (n : ℕ) (h : 0 < n) : sineMoment n =
    ((2*(n:ℝ)-1)*sineMoment (n-1) - (1/2:ℝ)^(2*n-1)*(√3/2))/(2*n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [sineStep, Nat.succ_sub_one, show 2*(n+1)-1 = 2*n+1 by omega]
    push_cast
    ring

theorem piBracket : 31415926535/10000000000 < π ∧ π < 31415926537/10000000000 := by
  have h := sineBracket 20
  have e : sineMoment 20 = 34461632205/274877906944 * (π/6) -
    1076778408885151/28411380461731840 * √3 := by
    rw [sinePos 20 (by decide)]
    rw [sinePos 19 (by decide)]
    rw [sinePos 18 (by decide)]
    rw [sinePos 17 (by decide)]
    rw [sinePos 16 (by decide)]
    rw [sinePos 15 (by decide)]
    rw [sinePos 14 (by decide)]
    rw [sinePos 13 (by decide)]
    rw [sinePos 12 (by decide)]
    rw [sinePos 11 (by decide)]
    rw [sinePos 10 (by decide)]
    rw [sinePos 9 (by decide)]
    rw [sinePos 8 (by decide)]
    rw [sinePos 7 (by decide)]
    rw [sinePos 6 (by decide)]
    rw [sinePos 5 (by decide)]
    rw [sinePos 4 (by decide)]
    rw [sinePos 3 (by decide)]
    rw [sinePos 2 (by decide)]
    rw [sinePos 1 (by decide)]
    rw [sineZero]
    ring
  rw [e] at h
  constructor <;> linarith [rootBracket.1, rootBracket.2]

def harmonic (n : ℕ) (a b : ℝ) (x : ℝ) :=
  a * sin x ^ (2*n) + b * (sin x ^ (2*n+1) * cos x)

theorem harmonicCont (n : ℕ) (a b : ℝ) : Continuous (harmonic n a b) := by
  unfold harmonic
  fun_prop

theorem harmonicIntegral (n : ℕ) (a b : ℝ) :
    (∫ x in (0:ℝ)..π/6, harmonic n a b x) =
    a * sineMoment n + b * ((1/2:ℝ)^(2*n+2)/(2*n+2)) := by
  unfold harmonic
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mixedMoment]
  rfl

private theorem sectorAdd {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0:ℝ)..π/6, f x + g x) =
    (∫ x in (0:ℝ)..π/6, f x) + ∫ x in (0:ℝ)..π/6, g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

def profile (x : ℝ) :=
  harmonic 0 (51258708672932909528870240653673/435803133409593286837500000000000 + (-379412546121090711329153709737/5587219659097349831250000000000)*√3) (-4421057492830547321/418299131250000000000 + (28306538339050161/4647768125000000000)*√3) x +
  harmonic 1 (31404607230158419401835515304717/54475391676199160854687500000000 + (-618881760727177745473260197521/1862406553032449943750000000000)*√3) (-4234305490420531007830001/2538343703207812500000000 + (194717064055135333331/205118683087500000000)*√3) x +
  harmonic 2 (40744079159907120062708382152459/1159050886727641720312500000000 + (-1093219108211634375122019727980367/54475391676199160854687500000000)*√3) (-406925565632546799417881/13795346213085937500000 + (24344118248819474916461/1678798745507812500000)*√3) x +
  harmonic 3 (-372345530012220445535921573345413/453961597301659673789062500000 + (50789535400267314298191436204759/103173090295831744042968750000)*√3) (22510440365028872222352829/83855997338115234375000 + (-11151973498351062308278093/46586665187841796875000)*√3) x +
  harmonic 4 (929460986300095406415561446795129/340471197976244755341796875000 + (-19025296293531813255567943945429/12799669096851306591796875000)*√3) (130842312154733989206169808174/19599751196016668701171875 + (-13012281816762468299778860287/5072876780145490722656250)*√3) x +
  harmonic 5 (563772269169588498146259736884971/7737981772187380803222656250 + (-3526473080731396357851058034800762/70931499578384324029541015625)*√3) (-40460183313154330394981826331984/375298939568171026611328125 + (231759279728424024011793789510896/3377690456113539239501953125)*√3) x +
  harmonic 6 (-10595791213976332878318233148078752/11199710459744893267822265625 + (35167482260959334974305020537992/55113830286234906005859375)*√3) (831121094030855369310408778870864/2627092576977197186279296875 + (-1138608664861880440947532917835664/2445913778564976690673828125)*√3) x +
  harmonic 7 (150235769123840123067195316635906704/42558899747030594417724609375 + (-15061215619732202025789236612471024/6079842821004370631103515625)*√3) (1798136879548707856806826675451392/273866793738935614013671875 + (-123522667290805260851756462587004416/212794498735152972088623046875)*√3) x +
  harmonic 8 (46384954381970721097611381589810688/1818756399445751898193359375 + (-27381209664736193607529534280883712/1788189065001285479736328125)*√3) (-999554037598877056338227403197483008/10133071368340617718505859375 + (274822380924230743554198880787316736/7881277730931591558837890625)*√3) x +
  harmonic 9 (-31441745076025693784973881622695575552/70931499578384324029541015625 + (4570841022932629916495279288473157632/16368807595011767083740234375)*√3) (1347701243904162137317616235100536832/1788189065001285479736328125 + (-7718836246948635168950144481283702784/23643833192794774676513671875)*√3) x +
  harmonic 10 (235869713375647542328015711619130097664/70931499578384324029541015625 + (-78646836055593414253038279163904/37388352337254638671875)*√3) (-19636182347489412427004791528492630016/4948709272910534234619140625 + (399509549296188272276771884503543578624/212794498735152972088623046875)*√3) x +
  harmonic 11 (-3587790060562124334265282482976158384128/212794498735152972088623046875 + (3721848250779639074793662806613295104/349416254080710955810546875)*√3) (1117278737328872007488762898173126508544/70931499578384324029541015625 + (-554485115742735639718548875937880997888/70931499578384324029541015625)*√3) x +
  harmonic 12 (13650092349458395123077607903830197927936/212794498735152972088623046875 + (-8602699063327891553500824600205387104256/212794498735152972088623046875)*√3) (-204948492253559788888509365437450944512/4172441151669666119384765625 + (5100724794913971290677310750118117376/203631099268088968505859375)*√3) x +
  harmonic 13 (-40680146531516257670469185430361764528128/212794498735152972088623046875 + (3654077559557651454177217945287394328576/30399214105021853155517578125)*√3) (5233032946559933369065063239287880810496/42558899747030594417724609375 + (-21530502673898819846827498472669708288/338306039324567523193359375)*√3) x +
  harmonic 14 (125156456791288922162045325030568493056/274573546755036093017578125 + (-6764440550693374472193458872941121896448/23643833192794774676513671875)*√3) (-432432118473978986503130965206917709824/1730036575082544488525390625 + (1026556268859787786283602113191840055296/7881277730931591558837890625)*√3) x +
  harmonic 15 (-186996437704429633722894559393903850553344/212794498735152972088623046875 + (273289134265801200216583203582214406144/496024472576114154052734375)*√3) (29416606416694852424145834215624079835136/70931499578384324029541015625 + (-15348616834619862359335671232878620966912/70931499578384324029541015625)*√3) x +
  harmonic 16 (22514472927127121135922163146981835276288/16368807595011767083740234375 + (-5559004201896762280402087151097696223232/6448318143489484002685546875)*√3) (-1138248476974523487461077690458470088704/2026614273668123543701171875 + (8886233531485464450199596510224228286464/30399214105021853155517578125)*√3) x +
  harmonic 17 (-123900351549066022313008156471313676894208/70931499578384324029541015625 + (19141865086445781686451884032803209216/17475116920025701904296875)*√3) (769142555795241457165542250190630551552/1244412273304988140869140625 + (-10764961758792195626840034188581666816/33632764143378057861328125)*√3) x +
  harmonic 18 (76224899273804318510807608049819935834112/42558899747030594417724609375 + (-239353442616647111116507122347149033996288/212794498735152972088623046875)*√3) (-1226391482777744651690029181241061801984/2239942091948978653564453125 + (37114298759906410045257377542555303936/131761299526410509033203125)*√3) x +
  harmonic 19 (-5482955532912662388136362314876160311296/3733236819914964422607421875 + (690484481062148499482134074183211024384/746647363982992884521484375)*√3) (861058131738154493535661600357329403904/2239942091948978653564453125 + (-2198963117367584184869539990482685263872/11199710459744893267822265625)*√3) x +
  harmonic 20 (3541078500657238949871921619593316007936/3733236819914964422607421875 + (-57400424739618916528386898160741515264/95724021023460626220703125)*√3) (-155947322614501245622579790821757812736/746647363982992884521484375 + (125248591430301317913737399866753024/1182526708873919677734375)*√3) x +
  harmonic 21 (-5158960978182639193267803775131713536/10947908562800482177734375 + (305037413369882028830367962529513078784/1018155496340444842529296875)*√3) (3445728247927279406640462744604639232/40726219853617793701171875 + (-43405367831855885339506600399788310528/1018155496340444842529296875)*√3) x +
  harmonic 22 (935071066968685502189803773353787392/5387066118203411865234375 + (-8710004177212046764151989339336736768/78319653564649603271484375)*√3) (-1063645347748750917314519892613922816/44267630275671514892578125 + (533309306085704005650069845262204928/44267630275671514892578125)*√3) x +
  harmonic 23 (-658125041768569290841695904273006592/14755876758557171630859375 + (1277893159775913573670821912289214464/44267630275671514892578125)*√3) (11183850933827672485375055495168/2623266979299052734375 + (-5591925466913836242687527747584/2623266979299052734375)*√3) x +
  harmonic 24 (21036785909081692273971329543176192/2951175351711434326171875 + (-13794911782810672060435388061188096/2951175351711434326171875)*√3) (-2795962733456918121343763873792/7869800937897158203125 + (1397981366728459060671881936896/7869800937897158203125)*√3) x +
  harmonic 25 (-1397981366728459060671881936896/2623266979299052734375 + (2795962733456918121343763873792/7869800937897158203125)*√3) (0 + (0)*√3) x

def sectorValue : ℝ :=
  (2158991702656701352226153698997/24211285189421849268750000000000 + (-135154034306379668518282898887/3822834503592923568750000000000) * √3) * (π/6) +
    ((-39268855496088459335863138097814011/882864514432267733584968750000000000) + (577289418166664525501664033163051/33496214639706634878562500000000000) * √3)

set_option maxHeartbeats 12000000 in
theorem sectorIntegral : (∫ x in (0:ℝ)..π/6, profile x) = sectorValue := by
  unfold profile sectorValue
  simp (disch := repeat' first | apply Continuous.add | exact harmonicCont _ _ _) only
    [sectorAdd, harmonicIntegral]
  rw [sinePos 25 (by decide)]
  rw [sinePos 24 (by decide)]
  rw [sinePos 23 (by decide)]
  rw [sinePos 22 (by decide)]
  rw [sinePos 21 (by decide)]
  rw [sinePos 20 (by decide)]
  rw [sinePos 19 (by decide)]
  rw [sinePos 18 (by decide)]
  rw [sinePos 17 (by decide)]
  rw [sinePos 16 (by decide)]
  rw [sinePos 15 (by decide)]
  rw [sinePos 14 (by decide)]
  rw [sinePos 13 (by decide)]
  rw [sinePos 12 (by decide)]
  rw [sinePos 11 (by decide)]
  rw [sinePos 10 (by decide)]
  rw [sinePos 9 (by decide)]
  rw [sinePos 8 (by decide)]
  rw [sinePos 7 (by decide)]
  rw [sinePos 6 (by decide)]
  rw [sinePos 5 (by decide)]
  rw [sinePos 4 (by decide)]
  rw [sinePos 3 (by decide)]
  rw [sinePos 2 (by decide)]
  rw [sinePos 1 (by decide)]
  rw [sineZero]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem sectorBound : 6/π * sectorValue < 151/10000000000 := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
  unfold sectorValue
  have h := mul_lt_mul_of_pos_right rootBracket.1 pi_pos
  linarith only [h, piBracket.1, piBracket.2, rootBracket.2]

theorem projectedSquare {f : ℝ → ℝ → ℝ}
    (h : ∀ θ ∈ Icc (0:ℝ) (π/6), (∫ r in (0:ℝ)..1, f θ r ^ 2) = profile θ) :
    6/π * (∫ θ in (0:ℝ)..π/6, ∫ r in (0:ℝ)..1, f θ r ^ 2) < 151/10000000000 := by
  have e : (∫ θ in (0:ℝ)..π/6, ∫ r in (0:ℝ)..1, f θ r ^ 2) = ∫ θ in (0:ℝ)..π/6, profile θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ π/6)]
    exact h
  rw [e, sectorIntegral]
  exact sectorBound

end ProjectiveMomentLifting.RealIntegral
