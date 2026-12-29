import ProjectiveMomentLifting.OrthoFitOrbit
import ProjectiveMomentLifting.Reflection

noncomputable section
namespace ProjectiveMomentLifting.OrthoFit
open MeasureTheory Quotient Finite DimensionBounds OrbitLaw

set_option maxHeartbeats 1200000
variable {d : ℕ} {K : Type*} [RCLike K]

theorem trace_affine {A : Square K d} {m : ℝ}
    (ht : (∑ i, RCLike.re (A i i)) = m) (a : ℝ) :
    (∑ i, RCLike.re (affine A (d*(d*a+1)) (-(d:ℝ)*a*m) i i)) = d*m := by
  simp [affine, RCLike.re_ofReal_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ht]
  <;> ring

def Pointwise (K : Type*) [RCLike K] (d : ℕ) (V : ℝ) : Prop :=
  ∀ (f : Vec K d → ℝ), BorelRay f → ∀ R : ℝ,
    (∀ M, Quotient.Basis M → |(∑ i, f (M i)) - 0| ≤ R) →
    ∃ A : Square K d, |∑ i, RCLike.re (A i i)| ≤ R ∧
      ∀ x, UnitVec x → |f x - Q A x| ≤ V*R

theorem assemble {U V : ℝ} (hu : 0 ≤ U) (hu' : U ≤ 4) (hv : 0 ≤ V)
    (h : ∀ f : Vec K d → ℝ, BorelRay f → ∀ r ∈ Radii f, U*r ∈ Errors f)
    (hp : Pointwise K d V) : Fits K d U V := by
  refine ⟨hu,hu',hv,?_⟩
  intro f hf R _ hR
  have hb : ∀ M, Quotient.Basis M → |(∑ i, f (M i)) - 0| ≤ R := by simpa using hR
  exact ⟨h f hf R ⟨0,hb⟩,hp f hf R hb⟩

private theorem real_axis {d : ℕ} (hd : 4 ≤ d) {f : ℝ → ℝ} {C B b v : ℝ}
    (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B)
    (haxis : |v + ((d:ℝ)-1)*f 0 - b| ≤ B) :
    |v - (d*((d:ℝ)/2+1))*(∫ t, t*f t ∂Beta.base d (1/2)) + b/2| ≤ 5/2*B := by
  have hp : SimplexTest d f (B+b) := by
    intro x hx h hp
    linarith [(abs_le.mp (hs x hx h hp)).2]
  have hn : SimplexTest d (fun t => -f t) (B-b) := by
    intro x hx h hp
    have e : (x.map (fun t => -f t)).sum = -(x.map f).sum := by
      clear hx h hp
      induction x with
      | nil => simp
      | cons t l ih => simp [ih, add_comm]
    rw [e]
    dsimp only
    linarith [(abs_le.mp (hs x hx h hp)).1]
  have h₁ := real_upper hd hm hc hp
  have h₂ := real_upper hd hm.neg (fun t => (abs_neg _).trans_le (hc t)) hn
  have ha := haxis
  unfold target at h₁ h₂
  simp only [mul_neg,integral_neg] at h₂
  have e := affine_integral (d := d) (by exact_mod_cast hd) (a := 1/2) (by norm_num) hm hc
  rw [abs_le] at ha ⊢
  constructor <;> linarith


private theorem complex_axis {d : ℕ} (hd : 4 ≤ d) (ha : Anchor d (2/(d+1)))
    {f : ℝ → ℝ} {C B b v : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B)
    (haxis : |v + ((d:ℝ)-1)*f 0 - b| ≤ B) :
    |v - d*((d:ℝ)+1)*(∫ t, t*f t ∂Beta.base d 1) +
      d/2*(∫ t, f t ∂Beta.base d 1) + b/2| ≤ 25/9*B := by
  have hp := complex_target hd ha hm hc hs
  have hn := complex_target hd ha hm.neg (fun t => (abs_neg _).trans_le (hc t))
    (B := B) (b := -b) (by
      intro x hx h he
      have e : (x.map (fun t => -f t)).sum = -(x.map f).sum := by
        clear hx h he
        induction x with
        | nil => simp
        | cons t l ih => simp [ih,add_comm]
      rw [e]
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (hs x hx h he)])
  have h₁ := haxis
  unfold target at hp hn
  simp only [mul_neg,integral_neg] at hn
  have e := affine_integral (d := d) (by exact_mod_cast hd) zero_lt_one hm hc
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith


theorem real_pointwise (hd : 4 ≤ d) : Pointwise ℝ d 3 := by
  intro f hf R hb
  obtain ⟨o,ht⟩ := traced_orbit (by omega : 2 ≤ d) Dirichlet.real_shape f hf
  have hh := o.haar.bound hb
  rw [sub_zero] at hh
  obtain ⟨C,hC⟩ := o.bounded_all
  refine ⟨affine o.A (d*(d*(1/2:ℝ)+1)) (-(d:ℝ)*(1/2)*o.m),?_,?_⟩
  · rwa [trace_affine ht]
  intro x hx
  have h := real_axis hd (o.measurable x hx) (hC x)
    (fun l hl hn hs => (o.list_average hx l hl hn hs).bound hb) ((o.axis x hx).bound hb)
  have hm := o.moment x hx
  push_cast at hm
  rw [eval_affine _ _ _ hx,← hm]
  rw [abs_le] at h hh ⊢
  constructor <;> linarith

theorem complex_pointwise (hd : 4 ≤ d) (ha : Anchor d (2/(d+1))) :
    Pointwise ℂ d (59/18) := by
  intro f hf R hb
  obtain ⟨o,ht⟩ := traced_orbit (by omega : 2 ≤ d) Dirichlet.complex_shape f hf
  have hh := o.haar.bound hb
  rw [sub_zero] at hh
  obtain ⟨C,hC⟩ := o.bounded_all
  refine ⟨affine o.A (d*(d*(1:ℝ)+1)) (-(d:ℝ)*1*o.m),?_,?_⟩
  · rwa [trace_affine ht]
  intro x hx
  have h := complex_axis hd ha (o.measurable x hx) (hC x)
    (fun l hl hn hs => (o.list_average hx l hl hn hs).bound hb) ((o.axis x hx).bound hb)
  have hm := o.moment x hx
  have he := o.mean x hx
  simp only [Nat.cast_one,div_one] at hm he
  rw [eval_affine _ _ _ hx,← hm,← he]
  rw [← he] at hh
  rw [abs_le] at h hh ⊢
  constructor <;> linarith

end ProjectiveMomentLifting.OrthoFit
