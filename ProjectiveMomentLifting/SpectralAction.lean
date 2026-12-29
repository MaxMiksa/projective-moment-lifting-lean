import ProjectiveMomentLifting.SpectralPair
import ProjectiveMomentLifting.SpectralMass
noncomputable section
open MeasureTheory Set Real
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1200000
variable {a b x : Space}

theorem powerAction (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (n : ℕ) (hx : ‖x‖ = 1)
    {g : Space → ℝ} (hg : Continuous g) :
    pair a b g (power x n) = ((-1:ℝ)^n * legendre n) *
      ∫ y, g y * (1-height ℝ x y)^n ∂sphere ℝ a := by
  have e := powerPair ha hb ho n x hx (continuous_const (y := (1:ℝ)))
  have q : pair a b (fun _ => 1) (power x n) =
      ∫ y, height ℝ x y ^ n ∂sphere ℝ b := by
    change pair a b (fun _ => 1) (power x n) = ∫ y, power x n y ∂sphere ℝ b
    rw [sphere,integral_map (eval_cont b).measurable.aemeasurable
      (powerCont x n).aestronglyMeasurable]
    simp [pair,power]
  rw [q,sphereScalar hb hx (g := fun t => t^n) (by fun_prop)] at e
  simp only [one_mul,← pow_mul,integral_pow,Nat.cast_mul,Nat.cast_ofNat,one_pow] at e
  rw [sphereScalar ha hx (g := fun t => (1-t)^n) (by fun_prop)] at e
  have eq : Haar.average ℝ a (power b n) b = (-1:ℝ)^n * legendre n := by
    apply mul_right_cancel₀ (massPos n).ne'
    rw [massLegendre]
    simpa [radialMass] using e.symm
  rw [powerPair ha hb ho n x hx hg,eq]

theorem pairTransport (U : Rot) (a b : Space) (g f : Space → ℝ) :
    pair (U.val a) (U.val b) g f = pair a b g f :=
  integral_mul_right_eq_self (μ := uniform Rot) (fun V : Rot => g (V.val a)*f (V.val b)) U

theorem pairSame {c d : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (ho' : @inner ℝ Space _ c d = 0) (g f : Space → ℝ) :
    pair a b g f = pair c d g f := by
  let U := rotation ℝ (ha.trans hc.symm)
  have eu : U.val a = c := rotation_self _
  have h : ‖U.val b‖ = ‖d‖ := (unitary.norm_map _ _).trans (hb.trans hd.symm)
  let V := rotation ℝ h
  have ev : V.val (U.val b) = d := rotation_self _
  have hc' : V.val c = c := by
    have e : @inner ℝ Space _ c (U.val b) = 0 := by rw [← eu,unitary.inner_map_map,ho]
    have z : @inner ℝ Space _ (U.val b - d) c = 0 := by
      rw [real_inner_comm,inner_sub_right,e,ho',sub_self]
    unfold V
    rw [rotation_apply,z,zero_div,zero_smul,sub_zero]
  rw [← pairTransport U a b,eu,← pairTransport V c (U.val b),hc',ev]

theorem pairDiag (a : Space) (f g : Space → ℝ) (cf : Continuous f) (cg : Continuous g) :
    pair a a f g = ∫ y, f y*g y ∂sphere ℝ a := by
  rw [sphere,integral_map (eval_cont a).measurable.aemeasurable (cf.mul cg).aestronglyMeasurable]
  rfl

theorem pairFrame (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : @inner ℝ Space _ a b = 0)
    {F : ℝ × ℝ → ℝ} (h : Test F) :
    3*pair a a (evalTest F) (evalTest F) + 6*pair a b (evalTest F) (evalTest F) ≤ 1 := by
  let v := EuclideanSpace.basisFun (Fin 3) ℝ
  let f := evalTest F
  let k (i : Fin 3) (U : Rot) := f (U.val (v i))
  have ci (i) : Continuous (k i) := (eval_continuous h.cont).comp (eval_cont _)
  let s (U : Rot) := k 0 U + k 1 U + k 2 U
  have cs : Continuous s := ((ci 0).add (ci 1)).add (ci 2)
  have z : (∫ U, s U * s U ∂uniform Rot) ≤ 1 := by
    apply le_trans (integral_mono (compactInt (cs.mul cs)) (integrable_const (1:ℝ)) ?_)
    · simp
    intro U
    have h' : |s U| ≤ 1 := eval_frame h.frame (OrbitLaw.rotate_basis v.orthonormal U)
    change s U * s U ≤ 1
    nlinarith [abs_le.mp h']
  have split (l : Rot → ℝ) (cl : Continuous l) :
      (∫ U, s U*l U ∂uniform Rot) =
        (∫ U, k 0 U*l U ∂uniform Rot) + (∫ U, k 1 U*l U ∂uniform Rot) +
        (∫ U, k 2 U*l U ∂uniform Rot) := by
    simp only [s,add_mul]
    rw [integral_add (compactInt (((ci 0).mul cl).add ((ci 1).mul cl))) (compactInt ((ci 2).mul cl)),
      integral_add (compactInt ((ci 0).mul cl)) (compactInt ((ci 1).mul cl))]
  have row (i : Fin 3) : (∫ U, k i U*s U ∂uniform Rot) =
      pair (v 0) (v i) f f + pair (v 1) (v i) f f + pair (v 2) (v i) f f := by
    simp_rw [mul_comm (k i _) (s _)]
    exact split _ (ci i)
  have diag (i : Fin 3) : pair (v i) (v i) f f = pair a a f f := by
    rw [pairDiag _ _ _ (eval_continuous h.cont) (eval_continuous h.cont),
      pairDiag _ _ _ (eval_continuous h.cont) (eval_continuous h.cont),
      independent (𝕜 := ℝ) (ha.trans (v.norm_eq_one i).symm)]
  have off (i j : Fin 3) (hij : i ≠ j) : pair (v i) (v j) f f = pair a b f f :=
    pairSame (v.norm_eq_one _) (v.norm_eq_one _) (v.orthonormal.2 hij) ha hb ho _ _
  rw [split s cs,row,row,row,diag,diag,diag,off 0 1 (by decide),off 0 2 (by decide),
    off 1 0 (by decide),off 1 2 (by decide),off 2 0 (by decide),off 2 1 (by decide)] at z
  change 3*pair a a f f + 6*pair a b f f ≤ 1
  linarith

end ProjectiveMomentLifting.JointBound
