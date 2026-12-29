import ProjectiveMomentLifting.Intervals

/-!
# Synchronized signed blocks for the real quotient

A block is tested against every bounded measurable function. Its two lists
have fixed coefficients with difference 11/8 and absolute sum 73/50.
Joining lists of the same sign preserves these coefficients at every stage.
The single axis test adds one to the bound.
-/

noncomputable section
namespace ProjectiveMomentLifting.NewBlocks
open MeasureTheory hiding average
open Set Grouped Finite
open Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)

def cost (f : ℝ → ℝ) (l k : List ℝ) :=
  567/400*(l.map f).sum - 17/400*(k.map f).sum

def Dominated (d : ℕ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ B, (∀ l k, Allowed d l → Allowed d k → cost f l k ≤ B) → z ≤ B

private theorem join_allowed {d e : ℕ} {l k : List ℝ} (hl : Allowed d l) (hk : Allowed e k)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    Allowed (d+e) (l.map (s*·) ++ k.map ((1-s)*·)) := by
  refine ⟨by simpa using Nat.add_le_add hl.1 hk.1,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg hs.1.le (hl.2.1 a ha)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (sub_nonneg.mpr hs.2.le) (hk.2.1 a ha)
  · have a := List.sum_map_mul_left l id s
    have b := List.sum_map_mul_left k id (1-s)
    simp only [id,List.map_id_fun,hl.2.2,hk.2.2,mul_one] at a b
    rw [List.sum_append,a,b]
    ring

theorem sync_join {d e : ℕ} {s x y : ℝ} {f : ℝ → ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hx : Dominated d (scale f s) x) (hy : Dominated e (scale f (1-s)) y) :
    Dominated (d+e) f (x+y) := by
  intro B h
  apply le_sub_iff_add_le.mp
  apply hx
  intro l k hl hk
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply hy
  intro l' k' hl' hk'
  have e := h _ _ (join_allowed hl hl' hs) (join_allowed hk hk' hs)
  simp only [cost,List.map_append,List.sum_append,List.map_map,Function.comp_def,scale] at e ⊢
  unfold scale
  linarith

/-- Here S is the total Beta shape, not twice the shape. -/
def value3 (f : ℝ → ℝ) (S x y z : ℝ) :=
  x*average f (1/2) (S-1/2)+y*average f (3/2) (S-3/2)+z*average f (5/2) (S-5/2)

def Block (d : ℕ) (S x y z : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ), Measurable f → ∀ C, (∀ t, |f t| ≤ C) →
    Dominated d f (value3 f S x y z)

private theorem scaled_slot {a b S : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : b < S)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    Integrable (fun t => average (scale f t) b (S-b)) (Beta.law S a) ∧
    average (fun t => average (scale f t) b (S-b)) S a = average f b (S+a-b) := by
  constructor
  · haveI := Beta.probability (hb.trans hs) ha
    haveI := Beta.probability hb (sub_pos.mpr hs)
    have hint : Integrable (fun p : ℝ × ℝ => f (p.1*p.2))
        ((Beta.law S a).prod (Beta.law b (S-b))) := by
      apply (integrable_const C).mono' (show Measurable
        (fun p : ℝ × ℝ => f (p.1*p.2)) by fun_prop).aestronglyMeasurable
      filter_upwards with p
      exact (Real.norm_eq_abs _).trans_le (hc _)
    exact hint.integral_prod_left
  have e := beta_product ha hb (sub_pos.mpr hs) hm hc
  rw [add_sub_cancel, ← add_sub_assoc, add_comm a S] at e
  exact e

theorem scale_block {S T : ℝ} (hs : 5/2 < S) (ht : 0 < T)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) (x y z : ℝ) :
    Integrable (fun t => value3 (scale f t) S x y z) (Beta.law S T) ∧
    average (fun t => value3 (scale f t) S x y z) S T = value3 f (S+T) x y z := by
  obtain ⟨hi,ei⟩ := scaled_slot ht (by norm_num : (0:ℝ)<1/2) (by linarith : 1/2 < S) hm hc
  obtain ⟨hj,ej⟩ := scaled_slot ht (by norm_num : (0:ℝ)<3/2) (by linarith : 3/2 < S) hm hc
  obtain ⟨hk,ek⟩ := scaled_slot ht (by norm_num : (0:ℝ)<5/2) hs hm hc
  have hij : Integrable (fun t => x*average (scale f t) (1/2) (S-1/2)+y*average (scale f t) (3/2) (S-3/2))
      (Beta.law S T) := (hi.const_mul x).add (hj.const_mul y)
  refine ⟨hij.add (hk.const_mul z),?_⟩
  unfold value3
  rw [average]
  rw [integral_add hij (hk.const_mul z),integral_add (hi.const_mul x) (hj.const_mul y),
    integral_const_mul,integral_const_mul,integral_const_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (x*·) ei) (congrArg (y*·) ej))
    (congrArg (z*·) ek)

theorem Block.join {d e : ℕ} {S T x y z u v w : ℝ}
    (hd : Block d S x y z) (he : Block e T u v w) (hs : 5/2 < S) (ht : 5/2 < T) :
    Block (d+e) (S+T) (x+u) (y+v) (z+w) := by
  intro f hm C hc B h
  have hs' : 0 < S := by linarith
  have ht' : 0 < T := by linarith
  haveI := Beta.probability hs' ht'
  obtain ⟨hi,ei⟩ := scale_block hs ht' hm hc x y z
  have ej := (scale_block ht hs' hm hc u v w).2
  rw [← complement hs' ht',add_comm T S] at ej
  have aux (b : ℝ) (hb : 0 < b) (hb' : b < T) :
      Integrable (fun t => average (scale f (1-t)) b (T-b)) (Beta.law S T) := by
    haveI := Beta.probability hb (sub_pos.mpr hb')
    have hint : Integrable (fun p : ℝ × ℝ => f ((1-p.1)*p.2))
        ((Beta.law S T).prod (Beta.law b (T-b))) := by
      apply (integrable_const C).mono' (show Measurable
        (fun p : ℝ × ℝ => f ((1-p.1)*p.2)) by fun_prop).aestronglyMeasurable
      filter_upwards with p
      exact (Real.norm_eq_abs _).trans_le (hc _)
    exact hint.integral_prod_left
  have hj : Integrable (fun t => value3 (scale f (1-t)) T u v w) (Beta.law S T) :=
    (((aux (1/2) (by norm_num) (by linarith)).const_mul u).add
      ((aux (3/2) (by norm_num) (by linarith)).const_mul v)).add
        ((aux (5/2) (by norm_num) ht).const_mul w)
  rw [show value3 f (S+T) (x+u) (y+v) (z+w) =
    value3 f (S+T) x y z + value3 f (S+T) u v w by unfold value3; ring, ← ei, ← ej]
  rw [average,average,← integral_add hi hj]
  refine (integral_mono_ae (hi.add hj) (integrable_const B) ?_).trans_eq (by simp)
  filter_upwards [Beta.support S T] with t hq
  exact sync_join hq (hd _ (show Measurable (scale f t) by unfold scale; fun_prop) C
    (fun _ => hc _)) (he _ (show Measurable (scale f (1-t)) by unfold scale; fun_prop) C
      (fun _ => hc _)) B h

def Anchor (d : ℕ) (z : ℝ) :=
  Block d ((d+4)/2) (-((d:ℝ)-2+z)/8) (((d:ℝ)-1)/2-(2-2*z)/8) (3/2-z/8)

structure Seeds : Prop where
  ordinary : Block 12 6 (-3/2) 6 0
  endpoints : ∀ d : ℕ, d = 6 ∨ 8 ≤ d ∧ d ≤ 19 → Anchor d 0 ∧ Anchor d (3/8)

theorem all_blocks (h : Seeds) {d : ℕ} (hd : d = 6 ∨ 8 ≤ d) : Anchor d (3/(d+2)) := by
  obtain ⟨a,r,ha,eq⟩ : ∃ a r : ℕ, (a = 6 ∨ 8 ≤ a ∧ a ≤ 19) ∧ d = a+12*r := by
    rcases hd with hd|hd
    · exact ⟨6,0,Or.inl rfl,by omega⟩
    exact ⟨8+(d-8)%12,(d-8)/12,Or.inr ⟨by omega,by omega⟩,by omega⟩
  have k : (6:ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
  have b : Anchor a (3/(d+2)) := by
    intro f hm C hc B hB
    have h₀ := (h.endpoints a ha).1 f hm C hc B hB
    have h₁ := (h.endpoints a ha).2 f hm C hc B hB
    have hp : 0 ≤ 8/((d:ℝ)+2) := by positivity
    have hq : 0 ≤ 1-8/((d:ℝ)+2) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    unfold value3 at h₀ h₁ ⊢
    rw [show 3/((d:ℝ)+2) = 3/8*(8/(d+2)) by ring]
    linarith only [mul_le_mul_of_nonneg_left h₀ hq,mul_le_mul_of_nonneg_left h₁ hp]
  have e : ∀ n : ℕ, Anchor (a+12*n) (3/(d+2)) := by
    intro n
    induction n with
    | zero => simpa using b
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      have u : (6:ℝ) ≤ ↑(a+12*n) := by exact_mod_cast (show 6 ≤ a+12*n by omega)
      have v := Block.join ih h.ordinary (by linarith) (by norm_num)
      unfold Anchor
      push_cast at v ⊢
      convert v using 1 <;> ring
  exact (congrArg (fun n => Anchor n (3/(d+2))) eq).mpr (e r)

private theorem combine {d A B C U V P T : ℝ} (k : 0 < d+2)
    (h1 : (1/2+(d-1)/2)*P = 1/2*U+(d-1)/2*V)
    (h2 : (1/2+((d-1)/2+1))*V = 1/2*B+((d-1)/2+1)*A)
    (h3 : (3/2+(d-1)/2)*U = 3/2*C+(d-1)/2*B)
    (e : U = d*T) :
    -(d-2+3/(d+2))/8*A + ((d-1)/2-(2-2*(3/(d+2)))/8)*B +
      (3/2-3/(d+2)/8)*C = d*(d/2+1)*T-d/8*P := by
  apply mul_left_cancel₀ (show 8*(d+2) ≠ 0 by positivity)
  calc
    _ = -(d^2-1)*A + (4*d^2+2*d-6)*B + (12*d+21)*C := by field_simp; ring
    _ = _ := by
      linear_combination 2*(d+2)*h1 + 2*(d-1)*h2 - 2*(4*d+7)*h3 + 4*(d+2)^2*e

/-- Two elevations and a first-moment tilt give the affine kernel
without requiring pointwise formulas at the ends of the interval. -/
theorem kernel {d : ℝ} (hd : 6 ≤ d) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    value3 f ((d+4)/2) (-(d-2+3/(d+2))/8) ((d-1)/2-(2-2*(3/(d+2)))/8)
      (3/2-3/(d+2)/8) =
    d*(d/2+1)*(∫ t, t*f t ∂Beta.base d (1/2))-d/8*(∫ t, f t ∂Beta.base d (1/2)) := by
  have h : 0 < (d-1)/2 := by linarith
  have a : (0:ℝ) < 1/2 := by norm_num
  have h1 := elevate a h hm (fun t _ => hc t)
  have h2 := elevate a (show 0 < (d-1)/2+1 by linarith) hm (fun t _ => hc t)
  have h3 := elevate (show (0:ℝ)<3/2 by norm_num) h hm (fun t _ => hc t)
  have e := Beta.tilt_left a h f
  rw [show (1/2+(d-1)/2)/(1/2)=d by ring] at e
  norm_num only [show (1:ℝ)/2+1=3/2 by norm_num,show (3:ℝ)/2+1=5/2 by norm_num] at h1 h2 h3 e
  rw [value3, Beta.base, show (d-1)*(1/2)=(d-1)/2 by ring,
    show (d+4)/2-1/2=(d-1)/2+1+1 by ring,show (d+4)/2-3/2=(d-1)/2+1 by ring,
    show (d+4)/2-5/2=(d-1)/2 by ring]
  exact combine (by linarith) h1 h2 h3 e

/-- Subtract the zero-slot value before testing, so padding contributes
exactly the same correction for every admissible length. -/
theorem real_target {d : ℕ} (hd : 6 ≤ d) (ha : Anchor d (3/(d+2)))
    {f : ℝ → ℝ} {C B b : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B) :
    d*((d:ℝ)/2+1)*(∫ t, t*f t ∂Beta.base d (1/2)) -
      d/8*(∫ t, f t ∂Beta.base d (1/2)) + (d-1)*f 0 ≤ 73/50*B + 11/8*b := by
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
  have h := ha g hg _ hg' (73/50*B+11/8*(b-d*f 0)) (by
    intro l k hl hk
    rw [cost,eq,eq]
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

private theorem real_axis {d : ℕ} (hd : 6 ≤ d) (ha : Anchor d (3/(d+2)))
    {f : ℝ → ℝ} {C B b v : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B)
    (haxis : |v + ((d:ℝ)-1)*f 0 - b| ≤ B) :
    |v - d*((d:ℝ)/2+1)*(∫ t, t*f t ∂Beta.base d (1/2)) +
      d/8*(∫ t, f t ∂Beta.base d (1/2)) + 3*b/8| ≤ 123/50*B := by
  have hp := real_target hd ha hm hc hs
  have hn := real_target hd ha hm.neg (fun t => (abs_neg _).trans_le (hc t))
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

theorem real_fit (hd : 6 ≤ d) (ha : Anchor d (3/(d+2))) {f : Vec ℝ d → ℝ} (hf : BorelRay f)
    {r : ℝ} (hr : r ∈ Radii f) : 123/50*r ∈ Errors f := by
  obtain ⟨o⟩ := OrbitLaw.finite_orbit (by omega : 2 ≤ d) Dirichlet.real_shape f hf
  obtain ⟨b,hb⟩ := hr
  obtain ⟨C,hC⟩ := o.bounded_all
  refine ⟨affine o.A (d*((d:ℝ)/2+1)) (-(d:ℝ)/8*o.m-3*b/8),hermitian_affine o.matrix _ _,?_⟩
  intro x hx
  have h := real_axis hd ha (o.measurable x hx) (hC x)
    (fun l hl hn hs => (o.list_average hx l hl hn hs).bound hb) ((o.axis x hx).bound hb)
  have hm := o.moment x hx
  have he := o.mean x hx
  push_cast at hm he
  rw [eval_affine _ _ _ hx,← hm,← he]
  convert h using 2
  ring

theorem real_quotient (h : Seeds) (hd : d = 6 ∨ 8 ≤ d) : Finite.Cquot ℝ d ≤ 123/50 :=
  (ratio_bounds (K := ℝ) (by omega : 3 ≤ d) (by norm_num : (0:ℝ) < 123/50)
    (fun _ hf _ hr => real_fit (by omega) (all_blocks h hd) hf hr)).2

end ProjectiveMomentLifting.NewBlocks
