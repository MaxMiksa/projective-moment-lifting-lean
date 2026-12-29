import ProjectiveMomentLifting.SpectralTower

noncomputable section
open Real MeasureTheory
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1200000

variable {a b x : Space} {F : ℝ × ℝ → ℝ}

def zonal (x : Space) (n : ℕ) : Func := ⟨power x n,powerCont _ _⟩
def sphereTest (h : Test F) : Func := ⟨evalTest F,eval_continuous h.cont⟩

theorem pairingSymm (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (u v : Func) :
    pairing a b u v = pairing a b v u := by
  change pair a b u v = pair a b v u
  rw [pairSame ha hb ho hb ha ((real_inner_comm a b).trans ho)]
  unfold pair
  apply integral_congr_ae
  filter_upwards with U
  exact mul_comm _ _

theorem diagSymm (a : Space) (u v : Func) : pairing a a u v = pairing a a v u := by
  change pair a a u v = pair a a v u
  unfold pair
  apply integral_congr_ae
  filter_upwards with U
  exact mul_comm _ _

theorem diagPos (a : Space) (u : Func) : 0 ≤ pairing a a u u := by
  change 0 ≤ pair a a u u
  exact integral_nonneg (fun _ => mul_self_nonneg _)

theorem diagEval (a : Space) (u v : Func) :
    pairing a a u v = ∫ y, u y*v y ∂sphere ℝ a :=
  pairDiag a u v u.continuous v.continuous

theorem constantOrth (ha : ‖a‖ = 1) (h : Test F) (x : Space) :
    pairing a a (sphereTest h) (zonal x 0) = 0 := by
  have e := vanishing h ha (continuous_const (y := (1:ℝ))) (spin (π/6))
    (fun _ hy => spinAlt h.alt hy)
  simp only [one_mul] at e
  rw [diagEval]
  simp only [sphereTest,zonal,ContinuousMap.coe_mk,power,pow_zero,mul_one]
  linarith

theorem linearOrth (ha : ‖a‖ = 1) (h : Test F) (x : Space) :
    pairing a a (sphereTest h) (zonal x 1) = 0 := by
  have e := quadCancel h ha x
  have z := constantOrth ha h x
  rw [diagEval] at z ⊢
  simp only [sphereTest,zonal,ContinuousMap.coe_mk,power,pow_zero,pow_one,mul_one] at z ⊢
  have cf := eval_continuous h.cont
  have q : (∫ y, quadratic x y * evalTest F y ∂sphere ℝ a) =
      (15/2)*(∫ y, evalTest F y * height ℝ x y ∂sphere ℝ a) -
      (3/2)*(∫ y, evalTest F y ∂sphere ℝ a) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_sub
      (sphereInt a (continuous_const.mul (cf.mul (height_cont x))))
      (sphereInt a (continuous_const.mul cf))]
    apply integral_congr_ae
    filter_upwards with y
    unfold quadratic
    ring
  linarith

def complementPower (x : Space) (n : ℕ) : Func :=
  ⟨fun y => (1-height ℝ x y)^n,(continuous_const.sub (height_cont x)).pow n⟩

theorem zonalAction (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (hx : ‖x‖ = 1) (n : ℕ) (g : Func) :
    pairing a b g (zonal x n) =
      ((-1:ℝ)^n * legendre n) * pairing a a g (complementPower x n) := by
  rw [diagEval]
  exact powerAction ha hb ho n hx g.continuous

theorem zonalZero (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (hx : ‖x‖ = 1) (f : Func) :
    zonal x 0 ∈ Eigenspace (pairing a a) (pairing a b) f 0 := by
  refine ⟨fun g => ?_,by simp⟩
  have e : complementPower x 0 = zonal x 0 := by ext; simp [complementPower,zonal,power]
  rw [zonalAction ha hb ho hx,e,pow_zero,one_mul]

theorem zonalOne (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (hx : ‖x‖ = 1) (h : Test F) :
    zonal x 1 ∈ tower (pairing a a) (pairing a b) (sphereTest h) 2 := by
  let l := (1/3:ℝ) • zonal x 0
  have hl := zonalZero ha hb ho hx (sphereTest h)
  rw [tower]
  refine Submodule.mem_sup.mpr ⟨l,?_,zonal x 1 - l,?_,by abel⟩
  · rw [tower]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ hl)
  · refine ⟨fun g => ?_,fun _ => ?_⟩
    · have e : complementPower x 1 = zonal x 0 - zonal x 1 := by
        ext; simp [complementPower,zonal,power]
      unfold l
      rw [map_sub,map_sub,zonalAction ha hb ho hx,e,map_sub,map_smul,map_smul,hl.1 g]
      norm_num [legendre,Nat.centralBinom,Nat.choose]
      <;> ring
    · unfold l
      rw [map_sub,linearOrth ha h,map_smul,constantOrth ha h,smul_zero,sub_zero]

def lowerPart (x : Space) (n : ℕ) : Func :=
  ∑ i ∈ Finset.range n, ((-1:ℝ)^i * (n.choose i : ℝ)) • zonal x i

theorem complementExpand (x : Space) (n : ℕ) :
    complementPower x n = lowerPart x n + ((-1:ℝ)^n) • zonal x n := by
  ext y
  simp only [complementPower,lowerPart,ContinuousMap.add_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,ContinuousMap.coe_mk,zonal,power,smul_eq_mul]
  rw [sub_eq_neg_add,add_pow,Finset.sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,neg_pow (height ℝ x y)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem zonalTower (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (hx : ‖x‖ = 1) (h : Test F) (n : ℕ) :
    zonal x n ∈ tower (pairing a a) (pairing a b) (sphereTest h) (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 1
    · subst n; exact zonalOne ha hb ho hx h
    let t := tower (pairing a a) (pairing a b) (sphereTest h)
    have l : lowerPart x n ∈ t n := by
      apply Submodule.sum_mem
      intro i hi
      have lt := Finset.mem_range.mp hi
      exact Submodule.smul_mem _ _ (towerMono _ _ _ (show i+1 ≤ n from lt) (ih i lt))
    let c := (-1:ℝ)^n * legendre n
    have lc : c • lowerPart x n ∈ t n := Submodule.smul_mem _ _ l
    obtain ⟨w,hw,ew⟩ := resolveTower lc le_rfl
    rw [tower]
    refine Submodule.mem_sup.mpr ⟨w,hw,zonal x n - w,⟨fun g => ?_,fun he => (e he).elim⟩,by abel⟩
    have z := ew g
    rw [map_smul,smul_eq_mul] at z
    have id : ((-1:ℝ)^n * legendre n)*(-1)^n = legendre n := by
      rw [mul_right_comm,← mul_pow]; norm_num
    rw [map_sub,map_sub,zonalAction ha hb ho hx,complementExpand,map_add,map_smul,
      smul_eq_mul,mul_add,← mul_assoc _ ((-1:ℝ)^n) _,id]
    unfold c at z
    linarith

end ProjectiveMomentLifting.JointBound
