import ProjectiveMomentLifting.PlaneMomentsBeta

/-! Both scalar fields give the same binomial mixture after normalization. -/
noncomputable section
namespace ProjectiveMomentLifting.PlaneMoments
open HighOrder HigherLift MeasureTheory

theorem choose_one (k l : ℕ) :
    ((k+l).choose k:ℝ) * radial 1 k * radial 1 l = radial 1 (k+l) := by
  have he : ((k+l).choose k:ℝ) * k.factorial * l.factorial = (k+l).factorial := by
    exact_mod_cast (show (k+l).choose k * k.factorial * l.factorial = (k+l).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l))
  simp only [radial_one,pow_add]
  rw [← he]
  ring

theorem choose_half (k l : ℕ) :
    ((2*(k+l)).choose (2*k):ℝ) * radial (1/2) k * radial (1/2) l =
      ((k+l).choose k:ℝ) * radial (1/2) (k+l) := by
  have he : ((2*(k+l)).choose (2*k):ℝ) * (2*k).factorial * (2*l).factorial =
      (2*(k+l)).factorial := by
    rw [mul_add]
    exact_mod_cast (show (2*k+2*l).choose (2*k) * (2*k).factorial * (2*l).factorial =
      (2*k+2*l).factorial by
        simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (2*k) (2*l)))
  have hr (n : ℕ) : radial (1/2) n * radial 1 n = (2*n).factorial := by
    rw [radial_one,radial_half]
  rw [← hr,← hr,← hr] at he
  apply mul_right_cancel₀ (show radial 1 k * radial 1 l ≠ 0 from
    (mul_pos (radial_pos one_pos _) (radial_pos one_pos _)).ne')
  calc
    _ = radial (1/2) (k+l) * radial 1 (k+l) := by rw [← he]; ring
    _ = _ := by rw [← choose_one]; ring

theorem coefficient (p : Plan) {k l i : ℕ} (h : k+l=i) :
    let a := 1/(p.n:ℝ)
    let b := ((p.d:ℝ)-1)*a
    ((if p.n=2 then (2*i).choose (2*k) else (i.choose k)^2 : ℕ) : ℝ) *
      (∫ t, t^l ∂Beta.law a (b-a)) * mass p k l = (i.choose k : ℝ)*mass p i 0 := by
  subst i
  intro a b
  let C : ℝ := ((if p.n=2 then (2*(k+l)).choose (2*k) else ((k+l).choose k)^2 : ℕ) : ℝ)
  have hc : C * radial a k * radial a l =
      ((k+l).choose k:ℝ) * radial a (k+l) := by
    rcases p.field with hn|hn
    · simp [C,a,hn]
      rw [← choose_one]
      ring
    · simpa [C,a,hn] using choose_half k l
  have ha : 0 < a := by unfold a; linarith [shape_lower p]
  have hd : (2:ℝ) < p.d := by exact_mod_cast (show 2 < p.d by have := dim p; omega)
  have he : 0 < b-a := by unfold b; nlinarith
  have hb : 0 < b := by linarith
  have ht := beta_radial ha he l 0
  simp only [HigherBeta.monomial,pow_zero,mul_one,Nat.add_zero,add_sub_cancel,
    show radial (b-a) 0 = 1 by rfl] at ht
  have hm : mass p k l * radial (a+b) (k+l) = radial a k * radial b l :=
    beta_radial ha hb k l
  have hi : mass p (k+l) 0 * radial (a+b) (k+l) = radial a (k+l) := by
    simpa only [Nat.add_zero,show radial b 0 = 1 by rfl,mul_one] using beta_radial ha hb (k+l) 0
  apply mul_right_cancel₀ (radial_pos (add_pos ha hb) (k+l)).ne'
  rw [mul_assoc _ (mass p k l),hm,mul_assoc _ (mass p (k+l) 0),hi,← hc,← ht]
  ring

theorem coefficient_mass (p : Plan) {k l i : ℕ} (h : k+l=i) :
    ((if p.n=2 then (2*i).choose (2*k) else (i.choose k)^2 : ℕ) : ℝ) *
      (mass p l 0 / mass p 0 l) * mass p k l = (i.choose k : ℝ)*mass p i 0 := by
  let a := 1/(p.n:ℝ)
  let b := ((p.d:ℝ)-1)*a
  have ha : 0 < a := by unfold a; linarith [shape_lower p]
  have hd : (2:ℝ) < p.d := by exact_mod_cast (show 2 < p.d by have := dim p; omega)
  have he : 0 < b-a := by unfold b; nlinarith
  have hb : 0 < b := by linarith
  have ht := beta_radial ha he l 0
  simp only [HigherBeta.monomial,pow_zero,mul_one,Nat.add_zero,add_sub_cancel,
    show radial (b-a) 0 = 1 by rfl] at ht
  have hl : mass p l 0 * radial (a+b) l = radial a l := by
    simpa only [Nat.add_zero,show radial b 0 = 1 by rfl,mul_one] using beta_radial ha hb l 0
  have hr : mass p 0 l * radial (a+b) l = radial b l := by
    simpa only [Nat.zero_add,show radial a 0 = 1 by rfl,one_mul] using beta_radial ha hb 0 l
  have eq : mass p l 0 / mass p 0 l = ∫ t, t^l ∂Beta.law a (b-a) := by
    apply (div_eq_iff (mass_pos p 0 l).ne').2
    apply mul_right_cancel₀ (radial_pos (add_pos ha hb) l).ne'
    rw [hl,mul_assoc,hr,ht]
  rw [eq]
  exact coefficient p h

end ProjectiveMomentLifting.PlaneMoments
