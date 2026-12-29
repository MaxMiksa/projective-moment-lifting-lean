import ProjectiveMomentLifting.ElevatedIntegral
import ProjectiveMomentLifting.ElevatedSmall

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

namespace Large
open Integral

def Anchor (d : ℕ) (z : ℝ) :=
  Block 731077922867292000 78932845283292000 d (d+2) (-((d:ℝ)-2+z)*3/5) (((d:ℝ)-1)/1-(2-2*(z))*3/5) (2-(z)*3/5)

theorem target_bound {d : ℕ} (hd : 4 ≤ d) (ha : Anchor d (2/(d+1)))
    {f : ℝ → ℝ} {C B b : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B) :
    d*((d:ℝ)/1+1)*(∫ t, t*f t ∂Beta.base d (1/1)) -
      d*3/5*(∫ t, f t ∂Beta.base d (1/1)) + (d-1)*f 0 ≤ 17389/10000*B + 7/5*b := by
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
  have h := ha g hg _ hg' (17389/10000*B+7/5*(b-d*f 0)) (by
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
  have eqk := Small.kernel hd' hm hc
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
      d*3/5*(∫ t, f t ∂Beta.base d (1/1)) + 2/5*b| ≤ 27389/10000*B := by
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
    {r : ℝ} (hr : r ∈ Radii f) : 27389/10000*r ∈ Errors f := by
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
    Finite.Cquot ℂ d ≤ 27389/10000 :=
  (ratio_bounds (K := ℂ) (by omega : 3 ≤ d) (by norm_num : (0:ℝ) < 27389/10000)
    (fun _ hf _ hr => fit hd ha hf hr)).2

end Large

end ProjectiveMomentLifting.Elevated
