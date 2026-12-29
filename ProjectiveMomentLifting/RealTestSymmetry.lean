import ProjectiveMomentLifting.RealTestAverage

noncomputable section
open Real Set
namespace ProjectiveMomentLifting.JointBound
set_option maxHeartbeats 1600000

def liftVec (x : Vec) : Space := point x.1 x.2.1 x.2.2

theorem frameLift {x y z : Vec} (h : orthogonal x y z) :
    Orthonormal ℝ ![liftVec x,liftVec y,liftVec z] := by
  have e (a b : Vec) : @inner ℝ Space _ (liftVec a) (liftVec b) = dot a b := by
    rw [← dot_inner]; rfl
  obtain ⟨xx,yy,zz,xy,yz,zx⟩ := h
  have yx : dot y x = 0 := by unfold dot at *; linarith
  have zy : dot z y = 0 := by unfold dot at *; linarith
  have xz : dot x z = 0 := by unfold dot at *; linarith
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [e,xx,yy,zz,xy,yz,zx,yx,zy,xz]

def descend (f : Space → ℝ) (p : ℝ × ℝ) := sym f (point (√(1-p.1-p.2)) (√p.1) (√p.2))

theorem descendEq {f : Space → ℝ} (he : ∀ x, f (-x) = f x) {x : Space} (hx : ‖x‖ = 1) :
    evalTest (descend f) x = sym f x := by
  have hx' := (unit_point x).mp hx
  have e0 (a b c : ℝ) : sym f (point (-a) b c) = sym f (point a b c) := by
    have k : point (-a) b c = -reflectY (reflectZ (point a b c)) := by
      ext i; fin_cases i <;> simp [point,reflectY,reflectZ]
    rw [k,symNeg he,symY,symZ]
  have e1 (a b c : ℝ) : sym f (point a (-b) c) = sym f (point a b c) := symY f (point a b c)
  have e2 (a b c : ℝ) : sym f (point a b (-c)) = sym f (point a b c) := symZ f (point a b c)
  simp only [evalTest,descend,show 1-x 1^2-x 2^2 = x 0^2 by linarith,Real.sqrt_sq_eq_abs]
  have e : point (x 0) (x 1) (x 2) = x := by ext i; fin_cases i <;> rfl
  rcases abs_choice (x 0) with h|h <;> rcases abs_choice (x 1) with k|k <;>
    rcases abs_choice (x 2) with l|l <;> rw [h,k,l] <;> simp only [e0,e1,e2,e]

theorem descendTest {f : Space → ℝ} (hc : Continuous f) (he : ∀ x, f (-x) = f x)
    (hb : Admissible f) : Test (descend f) := by
  refine ⟨(symCont hc).comp (point_cont (by fun_prop) (by fun_prop) (by fun_prop)),?_,?_⟩
  · intro x y z h
    have v := frameLift h
    change |evalTest (descend f) (liftVec x) + evalTest (descend f) (liftVec y) +
      evalTest (descend f) (liftVec z)| ≤ 1
    have hx : ‖liftVec x‖ = 1 := v.1 0
    have hy : ‖liftVec y‖ = 1 := v.1 1
    have hz : ‖liftVec z‖ = 1 := v.1 2
    rw [descendEq he hx,descendEq he hy,descendEq he hz]
    have b := symBound hb ![liftVec x,liftVec y,liftVec z] v
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Matrix.cons_val_succ] at b
    exact b
  · intro θ _ r hr i
    let s := √(1-r^2)
    let y (j : ℕ) := point (s*sin (θ+j*(π/6))) (s*cos (θ+j*(π/6))) r
    have h (j : ℕ) : ‖y j‖ = 1 := by
      rw [unit_point]
      change (s*sin (θ+j*(π/6)))^2 + (s*cos (θ+j*(π/6)))^2 + r^2 = 1
      have e : s^2 = 1-r^2 := Real.sq_sqrt (by nlinarith [hr.1,hr.2])
      rw [mul_pow,mul_pow,e]
      linear_combination (1-r^2)*sin_sq_add_cos_sq (θ+j*(π/6))
    have k (j : ℕ) : transverse (descend f) (polar θ r j) = sym f (y j) := by
      rw [← descendEq he (h j)]
      simp [transverse,evalTest,y,point,polar,s,mul_pow]
    have e : y (i+1) = turnBy 1 (y i) := by
      ext j
      fin_cases j <;> simp [y,turnBy,spin_apply,point,add_mul,← add_assoc,sin_add,cos_add] <;> ring
    rw [k,k,e,symStep he]

open Triangles TrineBounds

theorem symAt (g : Quotient.Vec ℝ 3 → ℝ) (he : ∀ x, g (-x) = g x) :
    2 * descend (fun x => g x) (0,0) = tau g := by
  let f (x : Space) := g x
  let x := point 1 0 0
  have e : reflectY x = x := by simp [x,reflectY,point]
  have z (i : ℕ) : foldSign reflectZ f (turnBy i x) = f (turnBy i x) := by
    have h : reflectZ (turnBy i x) = turnBy i x := by simp [reflectZ,turnBy,spin_apply,x,point]
    unfold foldSign; rw [h]; ring
  have eq : descend f (0,0) = cyclic (foldSign reflectZ f) x := by
    simp only [descend,sub_zero,Real.sqrt_one,Real.sqrt_zero]
    change (cyclic _ x + cyclic _ (reflectY x))/2 = _
    rw [e]; ring
  have e0 : (turnBy 0 x : Fin 3 → ℝ) = realPlane (K := ℝ) a0 := by
    rw [turnZero]; funext j; fin_cases j <;> simp [x,point,realPlane,a0,realRow,Quotient.plane]
  have e1 : (turnBy 1 x : Fin 3 → ℝ) = realPlane (K := ℝ) b2 := by
    funext j
    fin_cases j <;> norm_num [x,turnBy,spin_apply,point,realPlane,a1,a2,b0,b1,b2,realRow,
      Quotient.plane,show (1:ℝ)*(π/6)=π/6 by ring,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_six,Real.sin_pi_div_six,
      Real.cos_pi_div_three,Real.sin_pi_div_three] <;> first | rfl | ring
  have e2 : (turnBy 2 x : Fin 3 → ℝ) = -realPlane (K := ℝ) a1 := by
    funext j
    fin_cases j <;> norm_num [x,turnBy,spin_apply,point,realPlane,a1,a2,b0,b1,b2,realRow,
      Quotient.plane,show (2:ℝ)*(π/6)=π/3 by ring,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_six,Real.sin_pi_div_six,
      Real.cos_pi_div_three,Real.sin_pi_div_three] <;> first | rfl | ring
  have e3 : (turnBy 3 x : Fin 3 → ℝ) = -realPlane (K := ℝ) b0 := by
    funext j
    fin_cases j <;> norm_num [x,turnBy,spin_apply,point,realPlane,a1,a2,b0,b1,b2,realRow,
      Quotient.plane,show (3:ℝ)*(π/6)=π/2 by ring,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_six,Real.sin_pi_div_six,
      Real.cos_pi_div_three,Real.sin_pi_div_three] <;> first | rfl | ring
  have e4 : (turnBy 4 x : Fin 3 → ℝ) = realPlane (K := ℝ) a2 := by
    funext j
    fin_cases j <;> norm_num [x,turnBy,spin_apply,point,realPlane,a1,a2,b0,b1,b2,realRow,
      Quotient.plane,show (4:ℝ)*(π/6)=π-π/3 by ring,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_six,Real.sin_pi_div_six,
      Real.cos_pi_div_three,Real.sin_pi_div_three] <;> first | rfl | ring
  have e5 : (turnBy 5 x : Fin 3 → ℝ) = realPlane (K := ℝ) b1 := by
    funext j
    fin_cases j <;> norm_num [x,turnBy,spin_apply,point,realPlane,a1,a2,b0,b1,b2,realRow,
      Quotient.plane,show (5:ℝ)*(π/6)=π-π/6 by ring,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_six,Real.sin_pi_div_six,
      Real.cos_pi_div_three,Real.sin_pi_div_three] <;> first | rfl | ring
  change 2 * descend f (0,0) = _
  rw [eq]
  simp only [cyclic,alternate,z]
  simp only [f,e0,e1,e2,e3,e4,e5,he,tau,gap,plus,minus,Function.comp_apply]
  ring

theorem symmetrize (g : Quotient.Vec ℝ 3 → ℝ) (hc : Continuous g)
    (he : ∀ x, g (-x) = g x)
    (hb : ∀ U : Quotient.Square ℝ 3, Quotient.Basis U → |∑ i, g (U i)| ≤ 1) :
    ∃ F : ℝ × ℝ → ℝ, Test F ∧ 2 * F (0,0) = TrineBounds.tau g := by
  refine ⟨descend (fun x => g x),descendTest (hc.comp (continuous_pi fun i =>
    (EuclideanSpace.proj i).continuous)) (fun x => he x) ?_,symAt g he⟩
  intro u hu
  have h := OrbitLaw.coord_basis (EuclideanSpace.basisFun (Fin 3) ℝ)
    finrank_euclideanSpace_fin hu
  have e (i : Fin 3) : OrbitLaw.coords (EuclideanSpace.basisFun (Fin 3) ℝ) (u i) =
      (u i : Fin 3 → ℝ) := by
    funext j
    simp [OrbitLaw.coords,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  simpa [Fin.sum_univ_succ,e,add_assoc] using hb _ h

end ProjectiveMomentLifting.JointBound
