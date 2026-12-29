import ProjectiveMomentLifting.Tail
import ProjectiveMomentLifting.Finite

noncomputable section
namespace ProjectiveMomentLifting.Exceptional
open MeasureTheory Set Real Latitude Quotient
open ProjectiveMomentLifting.Finite

theorem normalization : Beta.Z (1/2) 1 = 2 := by
  have hw : Beta.weight (1/2) 1 = fun x => x ^ (-(1/2):ℝ) := by
    funext x
    rw [Beta.weight, show (1/2:ℝ)-1 = -(1/2) by ring, sub_self, rpow_zero, mul_one]
  rw [Beta.Z, hw, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2)))]
  norm_num [zero_rpow]

def pairPart (h : ℝ → ℝ) := ∫ t in (0:ℝ)..1, (2 + weight t)*h t
def tailPart (h : ℝ → ℝ) :=
  ∫ s in (0:ℝ)..1, weight s * (2/s * ∫ t in (0:ℝ)..s, h t)

theorem difference {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ t ∈ Ioo (0:ℝ) 1, |h t| ≤ C) :
    pairPart h - tailPart h =
      15/2*(∫ t, t*h t ∂Beta.base 3 (1/2)) - 3/2*(∫ t, h t ∂Beta.base 3 (1/2)) := by
  let μ := Beta.base 3 (1/2)
  have hi : Integrable h μ := Beta.bounded_integrable (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<(3-1)*(1/2)) hm hb
  have hj : Integrable (fun t => t*h t) μ := by
    apply Beta.bounded_integrable (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (0:ℝ)<(3-1)*(1/2)) (measurable_id.mul hm) (C := C)
    intro t ht
    rw [id_eq, abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans (hb t ht)
  rw [pairPart, tailPart, Tail.exceptional_integral hm hb,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hj.const_mul _) (hi.const_mul _), show μ = Beta.law (1/2) ((3-1)*(1/2)) from rfl,
    show (3-1)*(1/2:ℝ) = 1 by norm_num,
    Beta.integral_law (by norm_num) zero_lt_one, normalization, ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Beta.weight, show (1/2:ℝ)-1 = -(1/2) by ring, sub_self, rpow_zero, mul_one,
    rpow_neg ht.1.le, ← sqrt_eq_rpow]
  ring

/-- The common scalar is the contribution of the reflected coordinate
with density given by the mixing weight. -/
structure Mixture (f : Vec ℝ 3 → ℝ) extends Finite.Orbit f (1/2) where
  reflected : Vec ℝ 3 → ℝ
  tail : ∀ x, UnitVec x → basisAverage f (reflected x + tailPart (h x))
  pair : ∀ x, UnitVec x → basisAverage f ((2*h x 0 + reflected x + pairPart (h x))/2)

theorem fit {f : Vec ℝ 3 → ℝ} (G : Mixture f) {r : ℝ} (hr : r ∈ Radii f) :
    4*r ∈ Errors f := by
  obtain ⟨b,hb⟩ := hr
  refine ⟨affine G.A (15/2) (-(3/2)*G.m), hermitian_affine G.matrix _ _, ?_⟩
  intro x hx
  rw [eval_affine _ _ _ hx]
  obtain ⟨C,hC⟩ := G.bounded x hx
  have h := difference (G.measurable x hx) hC
  have ht := G.moment x hx
  have hm := G.mean x hx
  push_cast at ht hm
  rw [ht, hm] at h
  have ha := abs_le.mp ((G.axis x hx).bound hb)
  have hs := abs_le.mp ((G.tail x hx).bound hb)
  have hp := abs_le.mp ((G.pair x hx).bound hb)
  norm_num at ha
  rw [abs_le]
  constructor <;> linarith

theorem quotient (laws : ∀ f : Vec ℝ 3 → ℝ, BorelRay f → Nonempty (Mixture f)) :
    3/2 ≤ Cquot ℝ 3 ∧ Cquot ℝ 3 ≤ 4 :=
  ratio_bounds (by decide) (by norm_num) (fun f hf _ hr => fit (laws f hf).some hr)

end ProjectiveMomentLifting.Exceptional
