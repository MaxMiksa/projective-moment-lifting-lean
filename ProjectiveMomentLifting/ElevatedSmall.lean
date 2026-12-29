import ProjectiveMomentLifting.ElevatedIntegral

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

namespace Small
open Integral

def Anchor (d : ℕ) (z : ℝ) :=
  Block 729447560173332000 77302482589332000 d (d+2) (-((d:ℝ)-2+z)*3/5) (((d:ℝ)-1)/1-(2-2*(z))*3/5) (2-(z)*3/5)

private theorem combine {d A B C U V P T : ℝ} (k : 0 < d+1)
    (h1 : (1/1+(d-1)/1)*P = 1/1*U+(d-1)/1*V)
    (h2 : (1/1+((d-1)/1+1))*V = 1/1*B+((d-1)/1+1)*A)
    (h3 : ((1/1+1)+(d-1)/1)*U = (1/1+1)*C+(d-1)/1*B)
    (e : U = d*T) :
    (-(d-2+2/(d+1))*3/5)*A + ((d-1)/1-(2-2*(2/(d+1)))*3/5)*B +
      (2-(2/(d+1))*3/5)*C = d*(d/1+1)*T-d*3/5*P := by
  apply mul_left_cancel₀ k.ne'
  calc
    _ = -((d-2)*(d+1)+2)*3/5*A +
        ((d-1)/1*(d+1)-(2*(d+1)-2*2)*3/5)*B +
        (2*(d+1)-2*3/5)*C := by field_simp; ring
    _ = _ := by
      linear_combination 1*3/5*(d+1)*h1 + 1*3/5*(d-1)*h2 +
        (1*3/5-(d+1))*h3 + (d+1)^2/1*e

theorem kernel {d : ℝ} (hd : 4 ≤ d) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    value3 f (d+2) (-(d-2+2/(d+1))*3/5) ((d-1)/1-(2-2*(2/(d+1)))*3/5) (2-(2/(d+1))*3/5) =
    d*(d/1+1)*(∫ t, t*f t ∂Beta.base d (1/1))-d*3/5*(∫ t, f t ∂Beta.base d (1/1)) := by
  have h : 0 < (d-1)/1 := by linarith
  have a : (0:ℝ) < 1/1 := by norm_num
  have h1 := elevate a h hm (fun t _ => hc t)
  have h2 := elevate a (show 0 < (d-1)/1+1 by linarith) hm (fun t _ => hc t)
  have h3 := elevate (show (0:ℝ)<1/1+1 by norm_num) h hm (fun t _ => hc t)
  have e := Beta.tilt_left a h f
  rw [show (1/1+(d-1)/1)/(1/1)=d by ring] at e
  have u := combine (by linarith : 0 < d+1) h1 h2 h3 e
  rw [value3,Beta.base,show (d-1)*(1/1)=(d-1)/1 by ring]
  convert u using 1 <;> congr 2 <;> ring

theorem target_bound {d : ℕ} (hd : 4 ≤ d) (ha : Anchor d (2/(d+1)))
    {f : ℝ → ℝ} {C B b : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B) :
    d*((d:ℝ)/1+1)*(∫ t, t*f t ∂Beta.base d (1/1)) -
      d*3/5*(∫ t, f t ∂Beta.base d (1/1)) + (d-1)*f 0 ≤ 17319/10000*B + 7/5*b := by
  let g := fun t => f t - f 0
  have hg : Measurable g := hm.sub measurable_const
  have hg' : ∀ t, |g t| ≤ C+C := fun t =>
    (abs_sub _ _).trans (add_le_add (hc _) (hc _))
  have eq (l : List ℝ) : (l.map g).sum = (l.map f).sum - l.length*f 0 := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
      push_cast
      unfold g
      ring
  have h := ha g hg _ hg' (17319/10000*B+7/5*(b-d*f 0)) (by
    intro l k hl hk
    rw [cost,eq,eq]
    norm_num
    have u := (abs_le.mp (hs l hl.1 hl.2.1 hl.2.2)).2
    have v := (abs_le.mp (hs k hk.1 hk.2.1 hk.2.2)).1
    linarith)
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have e (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : average g u v = average f u v - f 0 := by
    haveI := Beta.probability hu hv
    unfold average g
    rw [integral_sub (Beta.bounded_integrable hu hv hm (fun t _ => hc t))
      (integrable_const _)]
    simp [average]
  unfold value3 at h

  rw [show (1:ℝ)/1=1 by norm_num] at *
  rw [e 1 _ (by norm_num) (by linarith), e 2 _ (by norm_num) (by linarith),
    e 3 _ (by norm_num) (by linarith)] at h
  have eqk := kernel hd' hm hc
  norm_num only [div_one] at eqk ⊢
  rw [← eqk]
  unfold value3
  linarith

variable {d : ℕ}

private theorem axis_bound {d : ℕ} (hd : 4 ≤ d) (ha : Anchor d (2/(d+1)))
    {f : ℝ → ℝ} {C B b v : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B)
    (haxis : |v + ((d:ℝ)-1)*f 0 - b| ≤ B) :
    |v - d*((d:ℝ)/1+1)*(∫ t, t*f t ∂Beta.base d (1/1)) +
      d*3/5*(∫ t, f t ∂Beta.base d (1/1)) + 2/5*b| ≤ 27319/10000*B := by
  have hp := target_bound hd ha hm hc hs
  have hn := target_bound hd ha hm.neg (fun t => (abs_neg _).trans_le (hc t))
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

  simp only [mul_neg,integral_neg] at hn

  rw [abs_le] at h₁ ⊢
  constructor <;> linarith

theorem fit (hd : 4 ≤ d) (ha : Anchor d (2/(d+1))) {f : Vec ℂ d → ℝ} (hf : BorelRay f)
    {r : ℝ} (hr : r ∈ Radii f) : 27319/10000*r ∈ Errors f := by
  obtain ⟨o⟩ := OrbitLaw.finite_orbit (by omega : 2 ≤ d) Dirichlet.complex_shape f hf
  obtain ⟨b,hb⟩ := hr
  obtain ⟨C,hC⟩ := o.bounded_all
  refine ⟨affine o.A (d*((d:ℝ)/1+1)) (-(d:ℝ)*3/5*o.m-2/5*b),hermitian_affine o.matrix _ _,?_⟩
  intro x hx
  have h := axis_bound hd ha (o.measurable x hx) (hC x)
    (fun l hl hn hs => (o.list_average hx l hl hn hs).bound hb) ((o.axis x hx).bound hb)
  have hm := o.moment x hx
  have he := o.mean x hx
  push_cast at hm he
  simp only [div_one] at h
  rw [eval_affine _ _ _ hx,← hm,← he]
  convert h using 2
  ring

theorem bound (hd : 4 ≤ d) (ha : Anchor d (2/(d+1))) :
    Finite.Cquot ℂ d ≤ 27319/10000 :=
  (ratio_bounds (K := ℂ) (by omega : 3 ≤ d) (by norm_num : (0:ℝ) < 27319/10000)
    (fun _ hf _ hr => fit hd ha hf hr)).2

end Small

end ProjectiveMomentLifting.Elevated
