import ProjectiveMomentLifting.CyclicIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
open MeasureTheory
namespace ProjectiveMomentLifting.Cyclic

theorem continuous_ev (p : List ℤ) : Continuous (fun t => ev t p) := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih => exact continuous_const.add (continuous_id.mul ih)

theorem divides (n : ℕ) (hn : n < 78) :
    ((common / (n+1:ℤ) : ℤ):ℝ) = (common:ℝ)/(n+1) := by
  have h : (List.range 78).all (fun j => decide
      (common / (j+1:ℤ) * (j+1:ℤ) = common)) = true := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr hn))
  apply (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).mpr
  exact_mod_cast e

theorem primitive_spec (p : List ℤ) (n : ℕ) (hn : n + p.length ≤ 78) :
    (∫ r in (0:ℝ)..1, r^n * ev r p) = (primitive n p:ℝ)/common := by
  induction p generalizing n with
  | nil => simp [ev, primitive]
  | cons c p ih =>
    simp only [List.length_cons] at hn
    have e (r : ℝ) : r^n * ev r (c::p) = r^n * c + r^(n+1) * ev r p := by
      rw [ev, pow_succ]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add
      (((continuous_id'.pow n).mul continuous_const).intervalIntegrable _ _)
      (((continuous_id'.pow (n+1)).mul (continuous_ev p)).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_pow, ih (n+1) (by omega),
      primitive, Int.cast_add, Int.cast_mul, divides n (by omega)]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have h := common_pos
    field_simp

theorem product_spec (p : List ℤ) (n q : ℕ) (hn : n + q*p.length ≤ 64+q) :
    (∫ r in (0:ℝ)..1, r^n * ev r radial * ev (r^q) p) =
      (productMoment n q p:ℝ)/common := by
  induction p generalizing n with
  | nil => simp [ev, productMoment]
  | cons c p ih =>
    rw [List.length_cons, Nat.mul_succ] at hn
    have e (r : ℝ) : r^n * ev r radial * ev (r^q) (c::p) =
        r^n * ev r radial * c + r^(n+q) * ev r radial * ev (r^q) p := by
      rw [ev, pow_add]; ring
    simp_rw [e]
    have hrad := continuous_ev radial
    have hc : Continuous (fun r : ℝ => ev (r^q) p) := (continuous_ev p).comp (continuous_id'.pow q)
    rw [intervalIntegral.integral_add
      ((((continuous_id'.pow n).mul hrad).mul continuous_const).intervalIntegrable _ _)
      ((((continuous_id'.pow (n+q)).mul hrad).mul hc).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, primitive_spec radial n
        (by rw [show radial.length = 14 by rfl]; omega),
      ih (n+q) (by omega), productMoment, Int.cast_add, Int.cast_mul]
    ring

def density (r : ℝ) := ev r radial / 50

theorem mode_integral (k : ℕ) (hk : k ≤ 32) :
    modeEnergy k = (4*(k:ℝ)+1) * (∫ r in (0:ℝ)..1, density r * zonal k (r^2))^2 := by
  have h := product_spec (leg k) 0 2 (by simp [leg]; omega)
  simp only [pow_zero, one_mul] at h
  simp only [density, zonal, div_mul_div_comm, intervalIntegral.integral_div,
    h, modeEnergy, energyNum]
  push_cast
  rw [mul_comm 2 k, pow_mul]
  ring

end ProjectiveMomentLifting.Cyclic
