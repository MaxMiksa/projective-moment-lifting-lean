import ProjectiveMomentLifting.DiscountOrbit
import ProjectiveMomentLifting.Weighted

/-! The real three-dimensional estimate after removing the common Haar average. -/
noncomputable section
namespace ProjectiveMomentLifting.Discount
open MeasureTheory Real Quotient Finite

theorem fit (f : Vec ℝ 3 → ℝ) (hf : BorelRay f) (r : ℝ) (hr : r ∈ Radii f) :
    u * r ∈ Errors f := by
  have ha := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  have hy : Continuous Weighted.Y := continuous_const.mul
    ((((coord_cont 0).abs.mul (coord_cont 1).abs).add
      ((coord_cont 0).abs.mul (coord_cont 2).abs)).add
      ((coord_cont 1).abs.mul (coord_cont 2).abs))
  exact fit_of_weight ha hy (Weighted.variance ha)
    (fun {_} hm {_} hb => Weighted.counting ha hm hb) f hf r hr

theorem real_quotient : Cquot ℝ 3 ≤ u :=
  (ratio_bounds (by decide) u_pos fit).2

theorem real_quotient_lt : Cquot ℝ 3 < 3.35 :=
  real_quotient.trans_lt u_lt

end ProjectiveMomentLifting.Discount
