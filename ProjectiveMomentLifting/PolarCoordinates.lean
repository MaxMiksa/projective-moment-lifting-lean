import ProjectiveMomentLifting.PolarApproximation
import ProjectiveMomentLifting.PolarMoments
import ProjectiveMomentLifting.PolarSector

noncomputable section
open Real Set MeasureTheory
namespace ProjectiveMomentLifting.JointBound.Spherical
open RealIntegral

set_option maxHeartbeats 1200000

def cylindrical (f : Plane → ℝ) := avg (f ∘ chart)

theorem chartCont : Continuous chart := by unfold chart; fun_prop

theorem cylTerm (a : ℝ) (m n : ℕ) :
    cylindrical (mono a m n) = a * J m n * moment n (1/2) := by
  have h (t : ℝ) : layer (mono a m n ∘ chart) t = a * J m n * t^n := by
    unfold layer J
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [Function.comp_apply, mono, chart, mul_pow]
    ring
  simp only [cylindrical, avg, h, integral_const_mul, betaPower]

theorem sphereTerm (a : ℝ) (m n : ℕ) :
    spherical (mono a m n) = a * J n m * moment m (1/2) := by
  have h (x : ℝ) : layer (mono a m n ∘ point) x = a * J n m * cos x^(2*m) := by
    unfold layer J
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro r hr
    simp only [Function.comp_apply, mono, point]
    rw [pow_mul, mul_pow, sq_abs, Real.sq_sqrt (by nlinarith [hr.1,hr.2]), mul_pow]
    ring
  simp only [spherical, h, intervalIntegral.integral_const_mul, cosine]
  field_simp [pi_ne_zero]
  ring

variable {f g : Plane → ℝ}

theorem cylSum (hf : Continuous f) (hg : Continuous g) :
    cylindrical (fun p => f p + g p) = cylindrical f + cylindrical g :=
  avgAdd (hf.comp chartCont) (hg.comp chartCont)

theorem sphereSum (hf : Continuous f) (hg : Continuous g) :
    spherical (fun p => f p + g p) = spherical f + spherical g := by
  have u := hf.comp pointCont
  have v := hg.comp pointCont
  unfold spherical
  rw [← mul_add, ← intervalIntegral.integral_add ((layerCont u).intervalIntegrable _ _)
    ((layerCont v).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  exact intervalIntegral.integral_add ((slice u x).intervalIntegrable _ _)
    ((slice v x).intervalIntegrable _ _)

theorem polyLaw (h : Poly f) : cylindrical f = spherical f := by
  induction h with
  | term a m n =>
    rw [cylTerm, sphereTerm, mul_assoc, mul_assoc, swap]
  | sum hf hg ih ik => rw [cylSum hf.cont hg.cont, sphereSum hf.cont hg.cont, ih, ik]

theorem cylConst (a : ℝ) : cylindrical (fun _ => a) = a := by
  simp [cylindrical,avg,layer,Function.comp_def,intervalIntegral.integral_const]

theorem sphereConst (a : ℝ) : spherical (fun _ => a) = a :=
  (polyLaw (constant a)).symm.trans (cylConst a)

def OnSquare (f g : Plane → ℝ) : Prop :=
  ∀ p : Plane, p.1 ∈ Icc (0:ℝ) 1 → p.2 ∈ Icc (0:ℝ) 1 → f p ≤ g p

theorem cylMono (hf : Continuous f) (hg : Continuous g) (h : OnSquare f g) :
    cylindrical f ≤ cylindrical g := by
  apply avgMono (hf.comp chartCont) (hg.comp chartCont)
  intro t ht r hr
  apply h (chart (t,r)) hr
  change (1-r^2)*t ∈ Icc (0:ℝ) 1
  have u : 0 ≤ 1-r^2 := by nlinarith [hr.1,hr.2]
  exact ⟨mul_nonneg u ht.1, mul_le_one₀ (by nlinarith) ht.1 ht.2⟩

theorem sphereMono (hf : Continuous f) (hg : Continuous g) (h : OnSquare f g) :
    spherical f ≤ spherical g := by
  have u := hf.comp pointCont
  have v := hg.comp pointCont
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 1/π)
  apply intervalIntegral.integral_mono_on pi_pos.le ((layerCont u).intervalIntegrable _ _)
    ((layerCont v).intervalIntegrable _ _)
  intro x _
  apply intervalIntegral.integral_mono_on zero_le_one ((slice u x).intervalIntegrable _ _)
    ((slice v x).intervalIntegrable _ _)
  intro r hr
  apply h (point (x,r))
  · change √(1-r^2)*|cos x| ∈ Icc (0:ℝ) 1
    exact ⟨by positivity, mul_le_one₀ (Real.sqrt_le_one.mpr (by nlinarith))
      (abs_nonneg _) (abs_cos_le_one _)⟩
  · exact ⟨sq_nonneg r, by change r^2 ≤ 1; nlinarith [hr.1,hr.2]⟩

theorem law (hf : Continuous f) : cylindrical f = spherical f := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨g,hg,e⟩ := approximate hf (show 0 < ε/2 by positivity)
    have h := hg.cont
    have u := cylMono hf (h.add (continuous_const (y := ε/2))) (by
      intro p hp hq
      linarith [(abs_le.mp (e p hp hq)).2])
    have v := sphereMono h (hf.add (continuous_const (y := ε/2))) (by
      intro p hp hq
      linarith [(abs_le.mp (e p hp hq)).1])
    rw [cylSum h continuous_const, cylConst, polyLaw hg] at u
    rw [sphereSum hf continuous_const, sphereConst] at v
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨g,hg,e⟩ := approximate hf (show 0 < ε/2 by positivity)
    have h := hg.cont
    have u := sphereMono hf (h.add (continuous_const (y := ε/2))) (by
      intro p hp hq
      linarith [(abs_le.mp (e p hp hq)).2])
    have v := cylMono h (hf.add (continuous_const (y := ε/2))) (by
      intro p hp hq
      linarith [(abs_le.mp (e p hp hq)).1])
    rw [sphereSum h continuous_const, sphereConst, ← polyLaw hg] at u
    rw [cylSum hf continuous_const, cylConst] at v
    linarith

end ProjectiveMomentLifting.JointBound.Spherical

namespace ProjectiveMomentLifting.JointBound

theorem polarLaw : PolarLaw := by
  intro ψ hψ
  exact (Spherical.law hψ).trans (Spherical.sector ψ hψ)

end ProjectiveMomentLifting.JointBound
