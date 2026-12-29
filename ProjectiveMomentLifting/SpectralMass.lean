import ProjectiveMomentLifting.RealTestMoment

noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1000000

def radialMass (n : ℕ) := ∫ u in (0:ℝ)..1, (1-u^2)^n

theorem massStep (n : ℕ) :
    (2*(n:ℝ)+3)*radialMass (n+1) = (2*(n:ℝ)+2)*radialMass n := by
  let f (u : ℝ) := u * (1-u^2)^(n+1)
  let g (u : ℝ) := (2*(n:ℝ)+3)*(1-u^2)^(n+1)
  let h (u : ℝ) := (2*(n:ℝ)+2)*(1-u^2)^n
  have cg : Continuous g := by unfold g; fun_prop
  have ch : Continuous h := by unfold h; fun_prop
  have d (u : ℝ) : HasDerivAt f (g u - h u) u := by
    unfold f g h
    convert (hasDerivAt_id' u).mul ((((hasDerivAt_id' u).pow 2).const_sub 1).pow (n+1)) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Nat.cast_ofNat,pow_succ _ n]
    <;> ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := f) (f' := fun u => g u - h u) (fun u _ => d u)
    ((cg.sub ch).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (ch.intervalIntegrable _ _)] at e
  unfold g h f at e
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e
  simpa [radialMass,sub_eq_zero] using e

theorem massPos (n : ℕ) : 0 < radialMass n := by
  induction n with
  | zero => norm_num [radialMass]
  | succ n ih =>
    have h := massStep n
    exact pos_of_mul_pos_right (h.symm ▸ (show 0 < (2*(n:ℝ)+2)*radialMass n by positivity))
      (by positivity : 0 ≤ 2*(n:ℝ)+3)

theorem massLegendre (n : ℕ) :
    ((-1:ℝ)^n * legendre n)*radialMass n = 1/(2*(n:ℝ)+1) := by
  induction n with
  | zero => norm_num [radialMass,legendre,Nat.centralBinom]
  | succ n ih =>
    have e := massStep n
    have h2 : 2*(n:ℝ)+2 ≠ 0 := by positivity
    have h3 : 2*(n:ℝ)+3 ≠ 0 := by positivity
    have h1 : 2*(n:ℝ)+1 ≠ 0 := by positivity
    rw [legendre_step,pow_succ,Nat.cast_add,Nat.cast_one,show 2*((n:ℝ)+1)+1=2*n+3 by ring]
    apply (eq_div_iff h3).mpr
    field_simp
    have k := (eq_div_iff h1).mp ih
    linear_combination ((-1:ℝ)^n*legendre n*(2*n+1))*e + (2*n+2)*k

theorem sphereScalar {a x : Space} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ y, g (height ℝ x y) ∂sphere ℝ a) = ∫ u in (0:ℝ)..1, g (u^2) := by
  obtain ⟨b,hb⟩ := Positive.basis_through (𝕜 := ℝ) (by simp [Space]) (0 : Fin 3) hx
  have q := Dirichlet.sphere_marginal b ha (by simp) 0
  rw [hb,Dirichlet.real_shape,Beta.base,Fintype.card_fin] at q
  norm_num at q
  rw [← integral_map (height_cont x).measurable.aemeasurable hg.aestronglyMeasurable,q,halfLaw]

end ProjectiveMomentLifting.JointBound
