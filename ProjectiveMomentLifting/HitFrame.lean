import ProjectiveMomentLifting.TrineBounds

noncomputable section
open Finset ComplexConjugate
namespace ProjectiveMomentLifting.HitFrame
open Triangles Quotient Slopes TrineBounds

def odds (a : ℝ) := (1-a)/a
def size (a : ℝ) := a/(1-a)
def along (a d : ℝ) := size a * (1+d)/2
def across (a d : ℝ) := size a * (1-d)/2
def angle (x y : ℝ) := (x-y)/(x+y)
def regular (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ cheb (angle x y) ≠ 1 ∧ cheb (angle x y) ≠ -1

/-- Scalar data on squared coordinates. Only the second branch of the
two-hit locus is needed, by taking the first hit as coordinate axis. -/
structure Chart where
  B : ℝ → ℝ
  D : ℝ × ℝ → ℝ
  mb : Measurable B
  md : Measurable D
  bounds : ∀ x, 0 < x → 0 ≤ B x ∧ B x ≤ 2
  reciprocal : ∀ x, 0 < x → B x + B (1/x) = 2
  half : B (1/2) = 2
  small : ∀ x y, |D (x,y)| ≤ 1
  odd : ∀ x y, D (y,x) = -D (x,y)
  rotate : ∀ x y a b, regular x y → regular a b → x+y = a+b →
    cheb (angle x y) = cheb (angle a b) → D (x,y) = D (a,b)
  partner : ∀ x y z, regular x y → regular x z → y*z = (1+x)^2 →
    D (x,y) + D (x,z) ≤ B x
  curve : ∀ x y r, regular x y → 0 < r → x*r = 1/4 → (1+x)^2 = 3*x*y →
    3 - B x - B r ≤ D (y,x)

variable {u v w : Row} {a b c d σ : ℝ}

theorem sizes (ha : 0 < a) (_hb : 0 < b) (_hc : c < 1) (hb' : b < 1)
    (hm : a+b+c = 2) (he : a*b*(1+d) = 2*(1-a)*(1-b)) :
    along b d = odds a ∧ across b d = (1-c)/(a*(1-b)) := by
  have h : 1-b ≠ 0 := by linarith
  unfold along across size odds
  constructor <;> field_simp
  · linarith
  have hf : b*(1-d)*a = 2*(1-c) := by linarith
  linarith only [congrArg (fun x => x*(1-b)) hf]

theorem charts (H : Triple u v w) (hu : 0 < p u) (hv : 0 < p v)
    (hw : 0 < p w) (hv' : p v < 1) (hw' : p w < 1) :
    along (p v) (dot u v) = odds (p u) ∧
    across (p v) (dot u v) * across (p w) (dot u w) = (1+odds (p u))^2 := by
  obtain ⟨h₁,h₂⟩ := sizes hu hv hw' hv' H.mass H.pair
  have h₃ := (sizes hu hw hv' hw' H.swap.rot.mass H.swap.rot.pair).2
  refine ⟨h₁,?_⟩
  rw [h₂,h₃,odds]
  have hv₁ : 1-p v ≠ 0 := by linarith
  have hw₁ : 1-p w ≠ 0 := by linarith
  field_simp
  ring

theorem odds_pos (ha : 0 < a) (ha' : a < 1) : 0 < odds a :=
  div_pos (by linarith) ha

theorem quarter (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) : odds (p u) * odds (p v) = 1/4 := by
  have he := same H hs hu hv hw' hh hk
  unfold odds
  field_simp
  linarith

theorem locus (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) :
    (1+odds (p u))^2 = 3*odds (p u)*across (p w) (dot u w) := by
  have he := same H hs hu hv hw' hh hk
  have hf := (charts H hu hv hw hv' hw').2
  have hg : across (p v) (dot u v) = 3*odds (p u) := by
    rw [(sizes hu hv hw' hv' H.mass H.pair).2,odds]
    have hn : 1-p v ≠ 0 := by linarith
    field_simp
    have e : 1-p w = 3*(1-p u)*(1-p v) := by linarith [H.mass]
    linarith only [congrArg (fun x => x*p u) e]
  rw [hg] at hf
  exact hf.symm

theorem regular_of (ha : 0 < a) (ha' : a < 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hn : cheb d ≠ 1) (hm : cheb d ≠ -1) :
    regular (along a d) (across a d) ∧ angle (along a d) (across a d) = d := by
  have hp : 0 < size a := div_pos ha (by linarith)
  have h₁ : 0 < 1+d := by
    by_contra! h
    apply hm
    rw [show d = -1 by linarith [hd.1]]
    norm_num [cheb]
  have h₂ : 0 < 1-d := by
    by_contra! h
    apply hn
    rw [show d = 1 by linarith [hd.2]]
    norm_num [cheb]
  have he : angle (along a d) (across a d) = d := by
    unfold angle along across
    apply (div_eq_iff (by positivity)).mpr
    ring
  exact ⟨⟨by unfold along; positivity,by unfold across; positivity,
    by rwa [he],by rwa [he]⟩,he⟩

variable (A : Chart)

def power (a : ℝ) := if a = 1 then (7 : ℝ) else 3 - A.B (odds a)

def score (a t h d : ℝ) : ℝ :=
  if a = 0 then 0 else if t = 0 then
    if h = 1 then power A a else if h = -1 then -power A a else
      if a = 1 then 0 else A.D (along a d,across a d)
  else 0

def value (σ : ℝ) (u : Row) := score A (p u) (t u) (σ*h u) (σ*(z u).re)

theorem score_neg (a t h d : ℝ) : score A a (-t) (-h) (-d) = -score A a t h d := by
  have he : along a (-d) = across a d := by unfold along across; ring
  have hf : across a (-d) = along a d := by unfold along across; ring
  simp only [score,neg_eq_zero,neg_eq_iff_eq_neg,neg_zero,neg_neg,he,hf,A.odd (along a d) (across a d)]
  by_cases h₁ : h = 1
  · norm_num [h₁]
    split_ifs <;> ring
  simp only [if_neg h₁]
  split_ifs <;> ring

theorem flip (u : Row) : value A (-1) u = -value A 1 u := by
  simpa [value,score] using score_neg A (p u) (t u) (h u) (z u).re

theorem power_bounds (ha : 0 < a) (ha' : a < 1) :
    1 ≤ power A a ∧ power A a ≤ 3 := by
  rw [power,if_neg ha'.ne]
  obtain ⟨h,g⟩ := A.bounds _ (odds_pos ha ha')
  constructor <;> linarith

theorem positive (hu : 0 < p u) (ha : p u < 1) (hh : hit σ u) :
    value A σ u = 3 - A.B (odds (p u)) := by
  simp [value,score,hu.ne',hh.1,hh.2,power,ha.ne]

theorem upper (hu : 0 < p u) (ha : p u < 1) (hh : ¬hit σ u) :
    value A σ u ≤ 1 := by
  unfold value score
  rw [if_neg hu.ne']
  split
  · rename_i ht
    rw [if_neg (show σ*h u ≠ 1 from fun h => hh ⟨ht,h⟩),if_neg ha.ne]
    split
    · linarith [(power_bounds A hu ha).1]
    exact (abs_le.mp (A.small _ _)).2
  norm_num


theorem negative (hu : 0 < p u) (ha : p u < 1) (ht : t u = 0) (hh : σ*h u = -1) :
    value A σ u ≤ -1 := by
  norm_num [value,score,hu.ne',ht,hh]
  linarith [(power_bounds A hu ha).1]

theorem dot_bounds (hu : 0 < p u) (hv : 0 < p v) :
    -1 ≤ dot u v ∧ dot u v ≤ 1 := by
  have ha := self_dot hu
  have hb := self_dot hv
  unfold dot at *
  constructor
  · nlinarith only [ha,hb,sq_nonneg ((z u).re+(z v).re),sq_nonneg ((z u).im+(z v).im),
      sq_nonneg (t u+t v)]
  nlinarith only [ha,hb,sq_nonneg ((z u).re-(z v).re),sq_nonneg ((z u).im-(z v).im),
      sq_nonneg (t u-t v)]

theorem miss_chart (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hv' : p v < 1)
    (hh : hit σ u) (ht : t v = 0) (hn : ¬hit σ v) (hm : σ*h v ≠ -1) :
    regular (along (p v) (dot u v)) (across (p v) (dot u v)) ∧
    value A σ v = A.D (along (p v) (dot u v),across (p v) (dot u v)) := by
  have hi : σ*h v ≠ 1 := fun e => hn ⟨ht,e⟩
  have he := hit_dot hu hv hs hh ht
  have hc : σ*h v = cheb (σ*(z v).re) := by
    have hq := real_circle hv ht
    have he' : h v = cheb (z v).re := by
      simp only [h,pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im,cheb]
      nlinarith only [congrArg (fun x => x*(z v).re) hq]
    rw [he',cheb,cheb]
    rcases hs with rfl|rfl <;> ring
  have hd : -1 ≤ σ*(z v).re ∧ σ*(z v).re ≤ 1 := by
    have hq := real_circle hv ht
    rcases hs with rfl|rfl <;> constructor <;> nlinarith
  obtain ⟨r,e⟩ := regular_of hv hv' (dot_bounds hu hv) (by rwa [← he]) (by rwa [← he])
  obtain ⟨s,f⟩ := regular_of hv hv' hd (by rwa [← hc]) (by rwa [← hc])
  refine ⟨r,?_⟩
  simp only [value,score,if_neg hv.ne',ht,if_true,if_neg hi,if_neg hm,if_neg hv'.ne]
  exact A.rotate _ _ _ _ s r (by unfold along across; ring) (by rw [e,f,← hc,← he])

theorem one_hit (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : ¬hit σ v) (hl : ¬hit σ w) :
    value A σ u + value A σ v + value A σ w ≤ 3 := by
  have hb := (A.bounds _ (odds_pos hu hu')).1
  rw [positive A hu hu' hh]
  by_cases ht : t v = 0
  · have ht' := H.flat hh.1 ht hw
    by_cases hm : σ*h v = -1
    · linarith only [hb,negative A hv hv' ht hm,upper A hw hw' hl]
    by_cases hm' : σ*h w = -1
    · linarith only [hb,negative A hw hw' ht' hm',upper A hv hv' hk]
    obtain ⟨r,e⟩ := miss_chart A hs hu hv hv' hh ht hk hm
    obtain ⟨s,f⟩ := miss_chart A hs hu hw hw' hh ht' hl hm'
    obtain ⟨h₁,h₂⟩ := charts H hu hv hw hv' hw'
    rw [h₁] at r e
    rw [(charts H.swap.rot hu hw hv hw' hv').1] at s f
    rw [e,f]
    linarith only [A.partner _ _ _ r s h₂]
  have ht' : t w ≠ 0 := fun e => ht (H.swap.rot.flat hh.1 e hv)
  simp only [value,score,if_neg hv.ne',if_neg hw.ne',if_neg ht,if_neg ht']
  linarith

theorem equal_parameters (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) (hl : hit σ w) :
    odds (p u) = 1/2 ∧ odds (p v) = 1/2 ∧ odds (p w) = 1/2 := by
  have e₁ := quarter H hs hu hv hw' hh hk
  have e₂ := quarter H.rot hs hv hw hu' hk hl
  have e₃ := quarter H.rot.rot hs hw hu hv' hl hh
  have h₁ := mul_right_cancel₀ (odds_pos hv hv').ne' (e₁.trans
    (e₂.symm.trans (mul_comm _ _)))
  have h₂ := mul_left_cancel₀ (odds_pos hu hu').ne' (e₁.trans
    (e₃.symm.trans (mul_comm _ _)))
  rw [h₁,h₂] at e₁
  have he : odds (p w) = 1/2 := by nlinarith [odds_pos hw hw']
  exact ⟨h₁.trans he,h₂.trans he,he⟩

theorem three_hits (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) (hl : hit σ w) :
    value A σ u + value A σ v + value A σ w ≤ 3 := by
  obtain ⟨h₁,h₂,he⟩ := equal_parameters H hs hu hv hw hu' hv' hw' hh hk hl
  rw [positive A hu hu' hh,positive A hv hv' hk,positive A hw hw' hl,h₁,h₂,he,A.half]
  norm_num

theorem no_mixed (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) : σ*h w ≠ -1 := by
  intro hm
  have ht := H.flat hh.1 hk.1 hw
  have hc := locus H hs hu hv hw hv' hw' hh hk
  have hd := hit_dot hu hw hs hh ht
  rw [hm,cheb] at hd
  have hf : (dot u w+1)*(2*dot u w-1)^2 = 0 := by linarith
  have he := (charts H.swap.rot hu hw hv hw' hv').1
  have hp := odds_pos hu hu'
  rcases mul_eq_zero.mp hf with h|h
  · rw [along,show dot u w = -1 by linarith] at he
    linarith
  have hy : 3 * across (p w) (dot u w) = odds (p u) := by
    rw [← he,along,across,show dot u w = 1/2 by linarith [sq_eq_zero_iff.mp h]]
    ring
  nlinarith [congrArg (fun x => x*odds (p u)) hy]

theorem two_hits (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) :
    value A σ u + value A σ v + value A σ w ≤ 3 := by
  by_cases hl : hit σ w
  · exact three_hits A H hs hu hv hw hu' hv' hw' hh hk hl
  have ht := H.flat hh.1 hk.1 hw
  have hq := quarter H hs hu hv hw' hh hk
  have hc := locus H hs hu hv hw hv' hw' hh hk
  rw [positive A hu hu' hh,positive A hv hv' hk]
  by_cases hm : σ*h w = -1
  · exact (no_mixed H hs hu hv hw hu' hv' hw' hh hk hm).elim
  obtain ⟨r,e⟩ := miss_chart A hs hu hw hw' hh ht hl hm
  rw [(charts H.swap.rot hu hw hv hw' hv').1] at r e
  have hh' := A.curve _ _ _ r (odds_pos hv hv') hq hc
  rw [A.odd] at hh'
  linarith only [e,hh']

theorem interior (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1) :
    value A σ u + value A σ v + value A σ w ≤ 3 := by
  have hu : 0 < p u := by linarith [H.mass]
  have hv : 0 < p v := by linarith [H.mass]
  have hw : 0 < p w := by linarith [H.mass]
  by_cases a : hit σ u
  · by_cases b : hit σ v
    · exact two_hits A H hs hu hv hw hu' hv' hw' a b
    by_cases c : hit σ w
    · linarith only [two_hits A H.rot.rot hs hw hu hv hw' hu' hv' c a]
    exact one_hit A H hs hu hv hw hu' hv' hw' a b c
  by_cases b : hit σ v
  · by_cases c : hit σ w
    · linarith only [two_hits A H.rot hs hv hw hu hv' hw' hu' b c]
    linarith only [one_hit A H.rot hs hv hw hu hv' hw' hu' b c a]
  by_cases c : hit σ w
  · linarith only [one_hit A H.rot.rot hs hw hu hv hw' hu' hv' c a b]
  linarith only [upper A hu hu' a,upper A hv hv' b,upper A hw hw' c]


theorem anti (H : Triple u v w) (hu : p u = 1) (hv : 0 < p v) :
    value A 1 v = -score A (p v) (t u) (h u) (z u).re := by
  obtain ⟨hz,ht⟩ := H.anti hu hv
  have hh : h v = -h u := by rw [h,h,hz,show (-z u)^3 = -(z u ^ 3) by ring,Complex.neg_re]
  simp only [value,one_mul,ht,hh,hz,Complex.neg_re,score_neg]

theorem zero (hu : p u = 0) : value A σ u = 0 := by simp [value,score,hu]

theorem complement (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) :
    power A a + power A b = 4 := by
  have ha' : a < 1 := by linarith
  have hb' : b < 1 := by linarith
  have hf : odds b = 1/odds a := by
    unfold odds
    rw [show 1-b = a by linarith,show 1-a = b by linarith,one_div,inv_div]
  rw [power,power,if_neg ha'.ne,if_neg hb'.ne,hf]
  linarith only [A.reciprocal _ (odds_pos ha ha')]

theorem pure (H : Triple u v w) (hu : p u = 1) :
    |value A 1 u + value A 1 v + value A 1 w| ≤ 3 := by
  have he : p v + p w = 1 := by linarith [H.mass]
  have h₁ : value A 1 u = score A 1 (t u) (h u) (z u).re := by simp [value,hu]
  rcases (p_nonneg v).eq_or_lt with hv|hv
  · rw [h₁,zero A hv.symm,anti A H.swap.rot hu (by linarith),show p w = 1 by linarith]
    simp
  rcases (p_nonneg w).eq_or_lt with hw|hw
  · rw [h₁,zero A hw.symm,anti A H hu hv,show p v = 1 by linarith]
    simp
  rw [h₁,anti A H hu hv,anti A H.swap.rot hu hw]
  have hv' : p v ≠ 1 := by linarith
  have hw' : p w ≠ 1 := by linarith
  have hc := complement A hv hw he
  have hs : power A 1 = 7 := by simp [power]
  simp only [score,if_neg hv.ne',if_neg hw.ne',if_neg hv',if_neg hw',
    one_ne_zero,if_false,if_true,hs]
  split_ifs <;> norm_num
  all_goals
    apply abs_le.mpr
    constructor <;> first | linarith only [hc] | linarith only
      [(abs_le.mp (A.small (along (p v) (z u).re) (across (p v) (z u).re))).1,
       (abs_le.mp (A.small (along (p v) (z u).re) (across (p v) (z u).re))).2,
       (abs_le.mp (A.small (along (p w) (z u).re) (across (p w) (z u).re))).1,
       (abs_le.mp (A.small (along (p w) (z u).re) (across (p w) (z u).re))).2]

theorem triple_bound (H : Triple u v w) :
    |value A 1 u + value A 1 v + value A 1 w| ≤ 3 := by
  rcases H.one.eq_or_lt with hu|hu
  · exact pure A H hu
  rcases H.two.eq_or_lt with hv|hv
  · rw [add_comm (value A 1 u)]; exact pure A H.swap hv
  rcases H.three.eq_or_lt with hw|hw
  · rw [add_comm _ (value A 1 w),← add_assoc]; exact pure A H.rot.rot hw
  have hn := interior A H (Or.inr rfl) hu hv hw
  simp only [flip] at hn
  exact abs_le.mpr ⟨by linarith,interior A H (Or.inl rfl) hu hv hw⟩

theorem frame_bound {f : Fin 3 → Row} (F : Frame univ f) :
    |∑ i, value A 1 (f i)| ≤ 3 := by
  simpa [Fin.sum_univ_succ,add_assoc] using triple_bound A (triple_of_frame F)


theorem score_bound (ha : 0 ≤ a) (ha' : a ≤ 1) (t h d : ℝ) :
    |score A a t h d| ≤ 7 := by
  rcases ha.eq_or_lt with e|e
  · norm_num [score,← e]
  have hp : |power A a| ≤ 7 := by
    rcases ha'.eq_or_lt with rfl|hr
    · norm_num [power]
    obtain ⟨l,r⟩ := power_bounds A e hr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold score
  split_ifs <;> first | exact hp | rw [abs_neg]; exact hp |
    exact (A.small _ _).trans (by norm_num) | norm_num

theorem measurable_score {Ω : Type*} [MeasurableSpace Ω] {a t h d : Ω → ℝ}
    (ma : Measurable a) (mt : Measurable t) (mh : Measurable h) (md : Measurable d) :
    Measurable (fun i => score A (a i) (t i) (h i) (d i)) := by
  have mp : Measurable (fun i => power A (a i)) :=
    Measurable.ite (measurableSet_eq_fun ma measurable_const) measurable_const
      (measurable_const.sub (A.mb.comp ((measurable_const.sub ma).div ma)))
  have ms : Measurable (fun i => size (a i)) := ma.div (measurable_const.sub ma)
  apply Measurable.ite (measurableSet_eq_fun ma measurable_const) measurable_const
  refine Measurable.ite (measurableSet_eq_fun mt measurable_const) ?_ measurable_const
  apply Measurable.ite (measurableSet_eq_fun mh measurable_const) mp
  apply Measurable.ite (measurableSet_eq_fun mh measurable_const) mp.neg
  apply Measurable.ite (measurableSet_eq_fun ma measurable_const) measurable_const
  exact A.md.comp (((ms.mul (measurable_const.add md)).div_const _).prodMk
    ((ms.mul (measurable_const.sub md)).div_const _))

namespace Barrier

/-- Every planar Bloch vector of the required norm has a real representative. -/
theorem realize {r x y : ℝ} (hr : 0 < r) (he : x^2+y^2=r^2) :
    ∃ w : Row, p w = r ∧ X w = x ∧ Y w = y ∧ t w = 0 := by
  suffices ∃ a b : ℝ, a^2+b^2=r ∧ a^2-b^2=x ∧ 2*a*b=y by
    obtain ⟨a,b,h₁,h₂,h₃⟩ := this
    refine ⟨realRow a b,by rwa [real_mass],?_,?_,by simp [t,T,cross,realRow]⟩
    · simpa [X,realRow] using h₂
    · simp [Y,realRow,cross]
      linarith
  have hx : 0 ≤ (r+x)/2 := by nlinarith
  let a := Real.sqrt ((r+x)/2)
  have ha : a^2 = (r+x)/2 := Real.sq_sqrt hx
  by_cases h : a = 0
  · have h₁ : x = -r := by rw [h] at ha; linarith
    rw [h₁] at he
    refine ⟨0,Real.sqrt r,?_,?_,?_⟩ <;> nlinarith [Real.sq_sqrt hr.le]
  have hb : (y/(2*a))^2 = (r-x)/2 := by
    rw [div_pow,mul_pow,ha]
    apply (div_eq_iff (by nlinarith [sq_pos_of_ne_zero h])).mpr
    linarith
  exact ⟨a,y/(2*a),by linarith,by linarith,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h)⟩

theorem complete (hu : p u < 1) (hv : p v < 1) (hl : 1 < p u+p v)
    (ht : t u = 0) (hs : t v = 0)
    (he : p u * p v * (1+dot u v) = 2*(1-p u)*(1-p v)) :
    ∃ w, Triple u v w ∧ t w = 0 ∧ 0 < p w ∧ p w < 1 := by
  let r := 2-p u-p v
  let x := -(p u*(z u).re+p v*(z v).re)
  let y := -(p u*(z u).im+p v*(z v).im)
  have hr : 0 < r := by unfold r; linarith
  have h₁ := scaled u
  have h₂ := scaled v
  simp only [dot,ht,hs] at he h₁ h₂
  have h : x^2+y^2 = r^2 := by unfold x y r; linarith only [he,h₁,h₂]
  obtain ⟨w,hp,hx,hy,hw⟩ := realize hr h
  have hq : p w < 1 := by rw [hp]; unfold r; linarith
  refine ⟨w,⟨?_,?_,?_,?_,hu.le,hv.le,hq.le⟩,hw,hp.symm ▸ hr,hq⟩
  · rw [hp]; unfold r; ring
  · rw [(coords w).1,hx]; unfold x; ring
  · rw [(coords w).2.1,hy]; unfold y; ring
  · simp [ht,hs,hw]

def layer (x : ℝ) (u : Row) : Row :=
  let a := (Real.sqrt (1/(1+x)) : ℂ)
  (a*u.1,a*u.2)

theorem layer_spec {x : ℝ} (hx : 0 < x) (hu : p u = 1) :
    p (layer x u) = 1/(1+x) ∧ z (layer x u) = z u ∧ t (layer x u) = t u := by
  let a := Real.sqrt (1/(1+x))
  have ha : a^2 = 1/(1+x) := Real.sq_sqrt (by positivity)
  have hpos : 0 < a := by unfold a; positivity
  have h₁ : ‖(layer x u).1‖^2 = a^2*‖u.1‖^2 := by
    simp [layer,a,norm_mul,mul_pow]
  have h₂ : ‖(layer x u).2‖^2 = a^2*‖u.2‖^2 := by
    simp [layer,a,norm_mul,mul_pow]
  have hc : cross (layer x u) = (a:ℂ)^2 * cross u := by
    simp only [layer,cross,map_mul,Complex.conj_ofReal]
    unfold a
    ring
  have hp : p (layer x u) = a^2 := by
    rw [p,h₁,h₂,← mul_add,← p,hu,mul_one]
  refine ⟨hp.trans ha,?_,?_⟩
  · apply Complex.ext <;> simp only [z,X,Y,h₁,h₂,hc,hp,hu,← Complex.ofReal_pow,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] <;> field_simp <;> ring
  simp only [t,T,hc,hp,hu,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring



/-- Only real projected bases and an estimate away from the six
directions are used. No symmetry is assumed for the test. -/
structure Test (g : Row → ℝ) (M : ℝ) : Prop where
  bounded : ∃ C : ℝ, ∀ u, p u ≤ 1 → t u = 0 → |g u| ≤ C
  frames : ∀ {u v w : Row}, Triple u v w → t u = 0 → t v = 0 → t w = 0 →
    |g u + g v + g w| ≤ 1
  away : ∀ {u : Row}, 0 < p u → p u < 1 → t u = 0 → |h u| ≠ 1 → |g u| ≤ M

variable {g : Row → ℝ} {M x : ℝ}

theorem layer_lt (hx : 0 < x) (hu : p u = 1) :
    0 < p (layer x u) ∧ p (layer x u) < 1 ∧ odds (p (layer x u)) = x := by
  rw [(layer_spec hx hu).1]
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith),?_⟩
  unfold odds
  field_simp

theorem layer_hit (hx : 0 < x) (hu : p u = 1) (hh : hit σ u) :
    hit σ (layer x u) := by
  obtain ⟨_,hz,ht⟩ := layer_spec hx hu
  exact ⟨ht.trans hh.1,by rw [h,hz]; exact hh.2⟩

theorem pair (H : Test g M) (hs : σ = 1 ∨ σ = -1)
    (hu : p u = 1) (hv : p v = 1) (hh : hit σ u) (hk : hit σ v)
    (hd : dot u v = -1/2) (hx : 2 ≤ x) :
    g (layer x u) + g (layer (1/(4*x)) v) ≤ 1+M := by
  have hx' : 0 < x := by linarith
  have hy : 0 < 1/(4*x) := by positivity
  obtain ⟨a,b,c⟩ := layer_lt hx' hu
  obtain ⟨d,e,f⟩ := layer_lt hy hv
  have l := layer_hit hx' hu hh
  have k := layer_hit hy hv hk
  have hp : odds (p (layer x u)) * odds (p (layer (1/(4*x)) v)) = 1/4 := by
    rw [c,f]
    field_simp
    ring
  unfold odds at hp
  field_simp at hp
  have hd' : dot (layer x u) (layer (1/(4*x)) v) = -1/2 := by
    rw [dot,(layer_spec hx' hu).2.1,(layer_spec hy hv).2.1,
      (layer_spec hx' hu).2.2,(layer_spec hy hv).2.2]
    exact hd
  obtain ⟨w,F,ht,hw,hw'⟩ := complete b e (by linarith [mul_pos a d]) l.1 k.1
    (by rw [hd']; linarith)
  have hn : |h w| ≠ 1 := by
    intro he
    have hs' : |σ*h w| = 1 := by rw [abs_mul,he]; rcases hs with rfl|rfl <;> norm_num
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs' with j|j
    · have ha := (equal_parameters F hs a d hw b e hw' l k ⟨ht,j⟩).1
      linarith
    exact no_mixed F hs a d hw b e hw' l k j
  linarith only [(abs_le.mp (H.frames F l.1 k.1 ht)).2,(abs_le.mp (H.away hw hw' ht hn)).1]

structure Axis (σ : ℝ) (u v : Row) : Prop where
  unit : p u = 1
  vertex : hit σ u
  normal : p v = 1
  flat : t v = 0
  opposite : z v = -z u

variable {u' v' w' : Row}

theorem split_axis (H : Test g M) (a : Axis σ u u') (hx : 0 < x) :
    -1 ≤ g u' + g (layer x u) + g (layer (1/x) u) := by
  have hy : 0 < 1/x := by positivity
  obtain ⟨p₁,z₁,t₁⟩ := layer_spec hx a.unit
  obtain ⟨p₂,z₂,t₂⟩ := layer_spec hy a.unit
  have hp : p (layer x u) + p (layer (1/x) u) = 1 := by
    rw [p₁,p₂]
    field_simp
    ring
  have h₁ := t₁.trans a.vertex.1
  have h₂ := t₂.trans a.vertex.1
  have F : Triple u' (layer x u) (layer (1/x) u) := by
    refine ⟨by linarith [a.normal],?_,?_,by rw [a.flat,h₁,h₂]; ring,a.normal.le,
      (layer_lt hx a.unit).2.1.le,(layer_lt hy a.unit).2.1.le⟩
    · rw [a.normal,a.opposite,z₁,z₂,Complex.neg_re]
      linarith only [congrArg (fun r => r*(z u).re) hp]
    rw [a.normal,a.opposite,z₁,z₂,Complex.neg_im]
    linarith only [congrArg (fun r => r*(z u).im) hp]
  exact (abs_le.mp (H.frames F a.flat h₁ h₂)).1

theorem step (H : Test g M) (hs : σ = 1 ∨ σ = -1)
    (a : Axis σ u u') (b : Axis σ v v') (hd : dot u v = -1/2) (hx : 2 ≤ x) :
    g (layer x u) - g v' - (2+M) ≤ g (layer (4*x) v) := by
  linarith only [pair H hs a.unit b.unit a.vertex b.vertex hd hx,
    split_axis H b (show 0 < 4*x by linarith)]

theorem bounded_step {f : ℝ → ℝ} {d C : ℝ} (hb : ∀ x, 2 ≤ x → f x ≤ C)
    (he : ∀ x, 2 ≤ x → f x + d ≤ f (4*x)) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((C-f 2)/d)
  have aux (m : ℕ) : 2 ≤ (4:ℝ)^m*2 ∧ f 2 + m*d ≤ f (4^m*2) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ,show (4:ℝ)^m*4*2 = 4*(4^m*2) by ring]
      push_cast
      constructor <;> linarith [he _ ih.1,ih.2,ih.1]
  linarith only [(div_lt_iff₀ hd).mp hn,(aux n).2,hb _ (aux n).1]

theorem cycle (H : Test g M) (hs : σ = 1 ∨ σ = -1)
    (a : Axis σ u u') (b : Axis σ v v') (c : Axis σ w w')
    (h₁ : dot u v = -1/2) (h₂ : dot v w = -1/2) (h₃ : dot w u = -1/2) :
    -(2+M)*3 ≤ g u' + g v' + g w' := by
  obtain ⟨C,hC⟩ := H.bounded
  let f := fun x => g (layer x u) + g (layer x v) + g (layer x w)
  have bound (x : ℝ) (hx : 2 ≤ x) : f x ≤ 3*C := by
    have h (r s : Row) (i : Axis σ r s) : g (layer x r) ≤ C := by
      have hp : 0 < x := by linarith
      exact (abs_le.mp (hC _ (layer_lt hp i.unit).2.1.le (layer_hit hp i.unit i.vertex).1)).2
    unfold f
    linarith only [h _ _ a,h _ _ b,h _ _ c]
  have E (x : ℝ) (hx : 2 ≤ x) : f x + (-(2+M)*3-(g u'+g v'+g w')) ≤ f (4*x) := by
    unfold f
    linarith only [step H hs a b h₁ hx,step H hs b c h₂ hx,step H hs c a h₃ hx]
  exact sub_nonpos.mp (bounded_step bound E)


theorem Axis.reverse (a : Axis 1 u v) : Axis (-1) v u := by
  refine ⟨a.normal,⟨a.flat,?_⟩,a.unit,a.vertex.1,by rw [a.opposite,neg_neg]⟩
  have he : h v = -h u := by
    rw [h,h,a.opposite,show (-z u)^3 = -(z u^3) by ring,Complex.neg_re]
  linarith [a.vertex.2]

theorem reverse_dot (a : Axis 1 u u') (b : Axis 1 v v') :
    dot u' v' = dot u v := by
  simp [dot,a.opposite,b.opposite,a.flat,b.flat,a.vertex.1,b.vertex.1]

theorem vertices : Axis 1 a0 b0 ∧ Axis 1 a1 b1 ∧ Axis 1 a2 b2 := by
  have aux (x y : ℝ) (hp : p (realRow x y) = 1) (hf : f (realRow x y) = 3) :
      Axis 1 (realRow x y) (realRow (-y) x) := by
    have hq : p (realRow (-y) x) = 1 := by rw [real_mass] at hp ⊢; linarith
    refine ⟨hp,⟨by simp [t,T,realRow,cross],?_⟩,hq,by simp [t,T,realRow,cross],?_⟩
    · rw [f,hp,show c 1 = 2 by norm_num [c]] at hf
      linarith
    unfold z
    rw [hp,hq]
    apply Complex.ext <;> simp [X,Y,realRow,cross] <;> ring
  obtain ⟨ha,hb,hc,_⟩ := unit_rows
  obtain ⟨hd,he,hf,_⟩ := values
  exact ⟨by simpa [a0,b0] using aux _ _ ha hd,aux _ _ hb he,
    by simpa [a2,b2,neg_div] using aux _ _ hc hf⟩

theorem separations : dot a0 a1 = -1/2 ∧ dot a1 a2 = -1/2 ∧ dot a2 a0 = -1/2 := by
  obtain ⟨ha,hb,hc,_⟩ := unit_rows
  have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dot,z,t,ha,hb,hc]
  simp only [X,Y,T,a0,a1,a2,realRow,cross,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.ofReal_im,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  norm_num [div_pow,h₃]
  all_goals nlinarith


theorem Test.neg (H : Test g M) : Test (fun r => -g r) M := by
  constructor
  · obtain ⟨C,hC⟩ := H.bounded
    exact ⟨C,fun u hu ht => by rw [abs_neg]; exact hC u hu ht⟩
  · intro u v w h ha hb hc
    rw [← neg_add,← neg_add,abs_neg]
    exact H.frames h ha hb hc
  intro u ha hb hc hd
  rw [abs_neg]
  exact H.away ha hb hc hd

/-- A uniform estimate on the non-hit mixed rows limits the double
trine gap. The cyclic argument works before symmetry averaging. -/
theorem gap_bound (H : Test g M) :
    gap g ≤ 4+2*M := by
  obtain ⟨a,b,c⟩ := vertices
  obtain ⟨h₁,h₂,h₃⟩ := separations
  have hn := cycle H (Or.inl rfl) a b c h₁ h₂ h₃
  have hp := cycle H.neg (Or.inr rfl) a.reverse b.reverse c.reverse
    ((reverse_dot a b).trans h₁) ((reverse_dot b c).trans h₂) ((reverse_dot c a).trans h₃)
  unfold gap plus minus
  linarith

theorem ceiling (H : Test g (1/3)) :
    gap g ≤ 14/3 := by linarith only [gap_bound H]

end Barrier

end ProjectiveMomentLifting.HitFrame
