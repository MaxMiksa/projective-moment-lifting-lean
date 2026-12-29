import ProjectiveMomentLifting.ElevatedHalf

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

namespace RealRange
open Half

def Anchor (d : ℕ) (z : ℝ) :=
  Block 651676930581877200 22822748625877200 d ((d+4)/2) (-((d:ℝ)-2+z)*3/20) (((d:ℝ)-1)/2-(2-2*(z))*3/20) (3/2-(z)*3/20)

private theorem combine {d A B C U V P T : ℝ} (k : 0 < d+2)
    (h1 : (1/2+(d-1)/2)*P = 1/2*U+(d-1)/2*V)
    (h2 : (1/2+((d-1)/2+1))*V = 1/2*B+((d-1)/2+1)*A)
    (h3 : ((1/2+1)+(d-1)/2)*U = (1/2+1)*C+(d-1)/2*B)
    (e : U = d*T) :
    (-(d-2+3/(d+2))*3/20)*A + ((d-1)/2-(2-2*(3/(d+2)))*3/20)*B +
      (3/2-(3/(d+2))*3/20)*C = d*(d/2+1)*T-d*3/20*P := by
  apply mul_left_cancel₀ k.ne'
  calc
    _ = -((d-2)*(d+2)+3)*3/20*A +
        ((d-1)/2*(d+2)-(2*(d+2)-2*3)*3/20)*B +
        (3/2*(d+2)-3*3/20)*C := by field_simp; ring
    _ = _ := by
      linear_combination 2*3/20*(d+2)*h1 + 2*3/20*(d-1)*h2 +
        (2*3/20-(d+2))*h3 + (d+2)^2/2*e

theorem kernel {d : ℝ} (hd : 6 ≤ d) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    value3 f ((d+4)/2) (-(d-2+3/(d+2))*3/20) ((d-1)/2-(2-2*(3/(d+2)))*3/20) (3/2-(3/(d+2))*3/20) =
    d*(d/2+1)*(∫ t, t*f t ∂Beta.base d (1/2))-d*3/20*(∫ t, f t ∂Beta.base d (1/2)) := by
  have h : 0 < (d-1)/2 := by linarith
  have a : (0:ℝ) < 1/2 := by norm_num
  have h1 := elevate a h hm (fun t _ => hc t)
  have h2 := elevate a (show 0 < (d-1)/2+1 by linarith) hm (fun t _ => hc t)
  have h3 := elevate (show (0:ℝ)<1/2+1 by norm_num) h hm (fun t _ => hc t)
  have e := Beta.tilt_left a h f
  rw [show (1/2+(d-1)/2)/(1/2)=d by ring] at e
  have u := combine (by linarith : 0 < d+2) h1 h2 h3 e
  rw [value3,Beta.base,show (d-1)*(1/2)=(d-1)/2 by ring]
  convert u using 1 <;> congr 2 <;> ring

theorem target_bound {d : ℕ} (hd : 6 ≤ d) (ha : Anchor d (3/(d+2)))
    {f : ℝ → ℝ} {C B b : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B) :
    d*((d:ℝ)/2+1)*(∫ t, t*f t ∂Beta.base d (1/2)) -
      d*3/20*(∫ t, f t ∂Beta.base d (1/2)) + (d-1)*f 0 ≤ 144799/100000*B + 27/20*b := by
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
  have h := ha g hg _ hg' (144799/100000*B+27/20*(b-d*f 0)) (by
    intro l k hl hk
    rw [cost,eq,eq]
    norm_num
    have u := (abs_le.mp (hs l hl.1 hl.2.1 hl.2.2)).2
    have v := (abs_le.mp (hs k hk.1 hk.2.1 hk.2.2)).1
    linarith)
  have hd' : (6:ℝ) ≤ d := by exact_mod_cast hd
  have e (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : average g u v = average f u v - f 0 := by
    haveI := Beta.probability hu hv
    unfold average g
    rw [integral_sub (Beta.bounded_integrable hu hv hm (fun t _ => hc t))
      (integrable_const _)]
    simp [average]
  unfold value3 at h

  rw [e (1/2) _ (by norm_num) (by linarith), e (3/2) _ (by norm_num) (by linarith),
    e (5/2) _ (by norm_num) (by linarith)] at h
  rw [← kernel hd' hm hc]
  unfold value3
  linarith

variable {d : ℕ}

private theorem axis_bound {d : ℕ} (hd : 6 ≤ d) (ha : Anchor d (3/(d+2)))
    {f : ℝ → ℝ} {C B b v : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B)
    (haxis : |v + ((d:ℝ)-1)*f 0 - b| ≤ B) :
    |v - d*((d:ℝ)/2+1)*(∫ t, t*f t ∂Beta.base d (1/2)) +
      d*3/20*(∫ t, f t ∂Beta.base d (1/2)) + 7/20*b| ≤ 244799/100000*B := by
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

theorem fit (hd : 6 ≤ d) (ha : Anchor d (3/(d+2))) {f : Vec ℝ d → ℝ} (hf : BorelRay f)
    {r : ℝ} (hr : r ∈ Radii f) : 244799/100000*r ∈ Errors f := by
  obtain ⟨o⟩ := OrbitLaw.finite_orbit (by omega : 2 ≤ d) Dirichlet.real_shape f hf
  obtain ⟨b,hb⟩ := hr
  obtain ⟨C,hC⟩ := o.bounded_all
  refine ⟨affine o.A (d*((d:ℝ)/2+1)) (-(d:ℝ)*3/20*o.m-7/20*b),hermitian_affine o.matrix _ _,?_⟩
  intro x hx
  have h := axis_bound hd ha (o.measurable x hx) (hC x)
    (fun l hl hn hs => (o.list_average hx l hl hn hs).bound hb) ((o.axis x hx).bound hb)
  have hm := o.moment x hx
  have he := o.mean x hx
  push_cast at hm he
  rw [eval_affine _ _ _ hx,← hm,← he]
  convert h using 2
  ring

theorem bound (hd : 6 ≤ d) (ha : Anchor d (3/(d+2))) :
    Finite.Cquot ℝ d ≤ 244799/100000 :=
  (ratio_bounds (K := ℝ) (by omega : 3 ≤ d) (by norm_num : (0:ℝ) < 244799/100000)
    (fun _ hf _ hr => fit hd ha hf hr)).2

end RealRange

end ProjectiveMomentLifting.Elevated
