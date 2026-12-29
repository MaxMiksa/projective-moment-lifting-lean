import ProjectiveMomentLifting.Intervals
import ProjectiveMomentLifting.OddFive
import ProjectiveMomentLifting.OddSeven
import ProjectiveMomentLifting.OddAxis

/-!
# Real quotient bounds in dimensions five and seven

Orbit averaging turns the scalar estimate into a single quadratic
fit at every axis. The proof controls the signed residual directly
on adjusted tests, without iterating an approximate inverse.
-/

noncomputable section
namespace ProjectiveMomentLifting.Odd
open MeasureTheory Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Grouped Finite
open Quotient (Vec Radii Errors)

theorem fit {d A U : ℕ} {P N : Rows} (cert : Certificate d A U P N)
    (hd : d = 5 ∨ d = 7) {f : Vec ℝ d → ℝ} (hf : BorelRay f)
    {r : ℝ} (hr : r ∈ Radii f) : (U:ℝ)/unit*r ∈ Errors f := by
  obtain ⟨o⟩ := OrbitLaw.finite_orbit (by omega : 2 ≤ d) Dirichlet.real_shape f hf
  obtain ⟨c,hc⟩ := hr
  obtain ⟨C,hC⟩ := o.bounded_all
  refine ⟨affine o.A (d*((d:ℝ)/2+1))
    (-((A:ℝ)/unit)*o.m-(net P N-unit)/unit*c),hermitian_affine o.matrix _ _,?_⟩
  intro x hx
  have h := axis cert hd (o.measurable x hx) (hC x)
    (fun l hl hn hs => (o.list_average hx l hl hn hs).bound hc) ((o.axis x hx).bound hc)
  have hm := o.moment x hx
  have he := o.mean x hx
  push_cast at hm he
  rw [eval_affine _ _ _ hx,← hm,← he]
  convert h using 2
  ring

theorem quotient {d A U : ℕ} {P N : Rows} (cert : Certificate d A U P N)
    (hd : d = 5 ∨ d = 7) : Finite.Cquot ℝ d ≤ (U:ℝ)/unit := by
  have h : 0 < U := lt_of_lt_of_le (by unfold unit; omega) cert.cost
  exact (ratio_bounds (K := ℝ) (by omega : 3 ≤ d)
    (by unfold unit; positivity : (0:ℝ) < (U:ℝ)/unit)
    (fun _ hf _ hr => fit cert hd hf hr)).2

theorem real_five : Finite.Cquot ℝ 5 ≤ 24498/10000 := by
  exact (quotient Five.checked (Or.inl rfl)).trans (by norm_num [unit])

theorem real_seven : Finite.Cquot ℝ 7 ≤ 24313/10000 := by
  exact (quotient Seven.checked (Or.inr rfl)).trans (by norm_num [unit])

theorem real_five_lt : Finite.Cquot ℝ 5 < 2.45 :=
  real_five.trans_lt (by norm_num)

theorem real_seven_lt : Finite.Cquot ℝ 7 < 2.432 :=
  real_seven.trans_lt (by norm_num)

end ProjectiveMomentLifting.Odd
