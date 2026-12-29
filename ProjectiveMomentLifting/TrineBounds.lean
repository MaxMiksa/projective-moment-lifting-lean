import ProjectiveMomentLifting.Slopes

noncomputable section
open Finset ComplexConjugate
namespace ProjectiveMomentLifting.TrineBounds
open Triangles Quotient Slopes

variable {u v w : Row} {a b r σ : ℝ}

/-- The three weighted Bloch vectors sum to zero. The missing coordinate
is retained even when the ambient scalar field is real. -/
structure Triple (u v w : Row) : Prop where
  mass : p u + p v + p w = 2
  xr : p u * (z u).re + p v * (z v).re + p w * (z w).re = 0
  yi : p u * (z u).im + p v * (z v).im + p w * (z w).im = 0
  tail : p u * t u + p v * t v + p w * t w = 0
  one : p u ≤ 1
  two : p v ≤ 1
  three : p w ≤ 1

theorem triple_of_frame {f : Fin 3 → Row} (F : Frame univ f) :
    Triple (f 0) (f 1) (f 2) := by
  refine ⟨?_,?_,?_,?_,F.le_one (mem_univ _),F.le_one (mem_univ _),F.le_one (mem_univ _)⟩
  all_goals first | simpa [Fin.sum_univ_succ,add_assoc] using F.mass
                               | simpa [Fin.sum_univ_succ,add_assoc] using F.balance.1
                               | simpa [Fin.sum_univ_succ,add_assoc] using F.balance.2.1
                               | simpa [Fin.sum_univ_succ,add_assoc] using F.balance.2.2

theorem Triple.swap (H : Triple u v w) : Triple v u w := by
  exact ⟨by linarith [H.mass],by linarith [H.xr],by linarith [H.yi],
    by linarith [H.tail],H.two,H.one,H.three⟩

theorem Triple.rot (H : Triple u v w) : Triple v w u :=
  ⟨by linarith [H.mass],by linarith [H.xr],by linarith [H.yi],
    by linarith [H.tail],H.two,H.three,H.one⟩

theorem scaled (u : Row) :
    (p u * (z u).re)^2 + (p u * (z u).im)^2 + (p u * t u)^2 = p u ^ 2 := by
  rw [(coords u).1,(coords u).2.1,(coords u).2.2,sphere]

/-- Squaring the balance equation gives the codimension-one identity. -/
theorem Triple.pair (H : Triple u v w) :
    p u * p v * (1 + dot u v) = 2 * (1-p u) * (1-p v) := by
  have h₁ : p w * (z w).re = -(p u * (z u).re + p v * (z v).re) := by linarith [H.xr]
  have h₂ : p w * (z w).im = -(p u * (z u).im + p v * (z v).im) := by linarith [H.yi]
  have h₃ : p w * t w = -(p u * t u + p v * t v) := by linarith [H.tail]
  have h₄ : p w = 2-p u-p v := by linarith [H.mass]
  have hh := scaled w
  rw [h₁,h₂,h₃,h₄] at hh
  unfold dot
  linarith only [hh,scaled u,scaled v]

theorem Triple.anti (H : Triple u v w) (hu : p u = 1) (hv : 0 < p v) :
    z v = -z u ∧ t v = -t u := by
  have hh := H.swap.pair
  rw [hu,mul_one,sub_self,mul_zero] at hh
  have hd := (mul_eq_zero.mp hh).resolve_left hv.ne'
  have hz : z v = -z u := by
    apply eq_neg_of_add_eq_zero_left
    apply norm_eq_zero.mp
    nlinarith [pair_sq v u]
  have h₁ := self_dot hv
  have h₂ := self_dot (show 0 < p u by rw [hu]; norm_num)
  simp only [dot,hz,Complex.neg_re,Complex.neg_im] at hd h₁ h₂
  exact ⟨hz,by nlinarith [sq_nonneg (t v + t u)]⟩

theorem Triple.cubic_bound (H : Triple u v w) (_hu : p u < 1) (hv : p v < 1)
    (hw : p w < 1) (ht : p u ≤ 1/3) :
    |h v + h w| ≤ 6*p u := by
  have hm := H.mass
  have hn := p_nonneg u
  have hp : 0 < p u := by linarith
  have hq : (1/4 : ℝ) ≤ p v * p w := by
    nlinarith [show 0 ≤ (p v - 1/2)*(p w - 1/2) from
      mul_nonneg (by linarith) (by linarith)]
  have he := geometry v w
  have ho := overlap v w
  rw [H.rot.pair] at ho
  have hc : (h v + h w)^2 ≤ (6*p u)^2 := by
    have ht' : 4*(1-p v)*(1-p w) ≤ p u ^ 2 := by
      rw [show p u = (1-p v)+(1-p w) by linarith]
      nlinarith [sq_nonneg (p v-p w)]
    nlinarith only [ht',he,ho,mul_le_mul_of_nonneg_right hq (sq_nonneg (h v+h w))]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def cheb (x : ℝ) := 4*x^3-3*x

theorem real_circle (hu : 0 < p u) (ht : t u = 0) :
    (z u).re ^ 2 + (z u).im ^ 2 = 1 := by
  have he := self_dot hu
  simp only [dot,ht] at he
  nlinarith

theorem circle_norm (hu : 0 < p u) (ht : t u = 0) : ‖z u‖ = 1 := by
  have he := real_circle hu ht
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm] at he
  nlinarith [norm_nonneg (z u)]

def hit (σ : ℝ) (u : Row) : Prop := t u = 0 ∧ σ*h u = 1

theorem hit_cube (hu : 0 < p u) (hs : σ = 1 ∨ σ = -1) (hh : hit σ u) :
    z u ^ 3 = (σ : ℂ) := by
  have hn : ‖z u ^ 3‖ ^ 2 = 1 := by rw [norm_pow,circle_norm hu hh.1]; norm_num
  rw [Complex.sq_norm,Complex.normSq_apply] at hn
  have he := hh.2
  unfold h at he
  apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im] <;>
    rcases hs with rfl|rfl <;> nlinarith

theorem hit_dot (hu : 0 < p u) (hv : 0 < p v) (hs : σ = 1 ∨ σ = -1)
    (hh : hit σ u) (ht : t v = 0) : σ * h v = cheb (dot u v) := by
  let q := z u * conj (z v)
  have hr : dot u v = q.re := by simp [dot,q,hh.1]
  have hn : ‖q‖ ^ 2 = 1 := by
    unfold q
    rw [norm_mul,Complex.norm_conj,circle_norm hu hh.1,circle_norm hv ht]
    norm_num
  rw [Complex.sq_norm,Complex.normSq_apply] at hn
  have hc : (q^3).re = σ*h v := by
    unfold q
    rw [mul_pow,hit_cube hu hs hh,← map_pow]
    simp only [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero]
  rw [← hc,hr]
  simp only [pow_succ, pow_zero, one_mul,Complex.mul_re,Complex.mul_im,cheb]
  nlinarith only [congrArg (fun x : ℝ => x * q.re) hn]


def bonus (a : ℝ) :=
  if a < 1/3 then 0 else if a = 1/3 then 1 else if a < 2/3 then a
  else if a = 2/3 then 0 else 1

def amp (a : ℝ) := if a = 1 then 13/6 else 1-a + bonus a / 6

/-- The exceptional values at weight 7/9 are recognized by their cubic
coordinate on the real circle. No explicit choice of angle is needed. -/
def score (a d x : ℝ) : ℝ :=
  if a = 0 then 0
  else if d = 0 ∧ |x| = 1 then amp a * x
  else if a = 1 then 0
  else if a = 7/9 ∧ d = 0 ∧ |x| = 143/343 then x * (343/858)
  else if 5/6 < a then x/6 else 0

def val (σ : ℝ) (u : Row) := score (p u) (t u) (σ*h u)
def test (u : Row) := val 1 u

theorem score_neg (a d x : ℝ) : score a d (-x) = -score a d x := by
  simp only [score,abs_neg]
  split_ifs <;> ring

theorem reflected (u : Row) : val (-1) u = -test u := by
  simp only [test,val,neg_mul,one_mul,score_neg]

theorem amp_bounds (ha : 0 < a) (hb : a < 1) :
    0 ≤ amp a ∧ amp a ≤ 1 ∧ (1/6 ≤ a → amp a ≤ 5/6) ∧
    (2/5 ≤ a → amp a ≤ 2/3) ∧ (5/6 < a → 1/6 ≤ amp a) := by
  rw [amp,if_neg hb.ne]
  unfold bonus
  split_ifs <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> linarith

theorem amp_pair (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) :
    amp a + amp b = 7/6 := by
  rw [amp,amp,if_neg (show a ≠ 1 by linarith),if_neg (show b ≠ 1 by linarith)]
  unfold bonus
  rcases lt_trichotomy a (1/3) with h|h|h
  · rw [if_pos h,if_neg (show ¬b < 1/3 by linarith),if_neg (show b ≠ 1/3 by linarith),
      if_neg (show ¬b < 2/3 by linarith),if_neg (show b ≠ 2/3 by linarith)]
    linarith
  · rw [h,show b = 2/3 by linarith]; norm_num
  rw [if_neg (not_lt.mpr h.le),if_neg h.ne']
  rcases lt_trichotomy a (2/3) with k|k|k
  · rw [if_pos k,if_neg (show ¬b < 1/3 by linarith),if_neg (show b ≠ 1/3 by linarith),
      if_pos (show b < 2/3 by linarith)]
    linarith
  · rw [k,show b = 1/3 by linarith]; norm_num
  rw [if_neg (not_lt.mpr k.le),if_neg k.ne',if_pos (show b < 1/3 by linarith)]
  linarith

theorem amp_small (ha : a < 1/3) : amp a = 1-a := by
  rw [amp,if_neg (by linarith),bonus,if_pos ha]; ring

theorem amp_large (ha : 2/3 < a) (hb : a < 1) : amp a = 1-a+1/6 := by
  rw [amp,if_neg hb.ne,bonus,if_neg (by linarith),if_neg (by linarith),
    if_neg (by linarith),if_neg ha.ne']

theorem val_hit (hu : 0 < p u) (hh : hit σ u) : val σ u = amp (p u) := by
  simp [val,score,hu.ne',hh.1,hh.2]

theorem val_zero (hu : p u = 0) : val σ u = 0 := by simp [val,score,hu]

theorem h_range (hs : σ = 1 ∨ σ = -1) (u : Row) :
    -1 ≤ σ*h u ∧ σ*h u ≤ 1 := by
  rcases hs with rfl|rfl <;> constructor <;> linarith [(abs_le.mp (h_bound u)).1,
    (abs_le.mp (h_bound u)).2]

theorem miss (hu : 0 < p u) (hv : p u < 1) (hs : σ = 1 ∨ σ = -1)
    (hh : ¬hit σ u) : val σ u ≤ 1/6 := by
  obtain ⟨hl,hr⟩ := h_range hs u
  rw [val,score,if_neg hu.ne']
  split
  · rename_i h
    rcases eq_or_eq_neg_of_abs_eq h.2 with h'|h'
    · exact (hh ⟨h.1,h'⟩).elim
    rw [h']
    linarith [(amp_bounds hu hv).1]
  rw [if_neg hv.ne]
  split
  · rename_i h
    linarith [le_abs_self (σ * Triangles.h u),h.2.2]
  split <;> linarith

theorem large_miss (hu : 5/6 < p u) (hv : p u < 1)
    (hh : ¬hit σ u) : val σ u ≤ σ*h u/6 := by
  have hp : 0 < p u := by linarith
  rw [val,score,if_neg hp.ne']
  split
  · rename_i h
    rcases eq_or_eq_neg_of_abs_eq h.2 with h'|h'
    · exact (hh ⟨h.1,h'⟩).elim
    rw [h']
    linarith [(amp_bounds hp hv).2.2.2.2 hu]
  rw [if_neg hv.ne,if_neg (fun h => by linarith [h.1])]

theorem small_positive (hu : 0 < p u) (hv : p u ≤ 5/6)
    (hh : ¬hit σ u) (he : 0 < val σ u) :
    p u = 7/9 ∧ t u = 0 ∧ σ*h u = 143/343 := by
  rw [val,score,if_neg hu.ne'] at he
  split at he
  · rename_i h
    rcases eq_or_eq_neg_of_abs_eq h.2 with h'|h'
    · exact (hh ⟨h.1,h'⟩).elim
    rw [h'] at he
    linarith [(amp_bounds hu (by linarith)).1]
  rw [if_neg (show p u ≠ 1 by linarith)] at he
  split at he
  · rename_i h
    refine ⟨h.1,h.2.1,?_⟩
    rcases eq_or_eq_neg_of_abs_eq h.2.2 with h'|h' <;> linarith
  rw [if_neg (not_lt.mpr hv)] at he
  exact (lt_irrefl _ he).elim


theorem Triple.flat (H : Triple u v w) (hu : t u = 0) (hv : t v = 0)
    (hw : 0 < p w) : t w = 0 := by
  have ht := H.tail
  rw [hu,hv,mul_zero,mul_zero,add_zero,zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left hw.ne'

/-- The three possible inner products relative to a positive vertex. -/
theorem special_roots {x : ℝ} (he : cheb x = 143/343) :
    x = -1/7 ∨ x = 13/14 ∨ x = -11/14 := by
  unfold cheb at he
  have hf : (x+1/7)*(x-13/14)*(x+11/14) = 0 := by linarith
  rcases mul_eq_zero.mp hf with hh|hh
  · rcases mul_eq_zero.mp hh with h|h
    · left; linarith
    · right; left; linarith
  right; right; linarith

theorem special_other (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (ht : p u < 2/5) (hw : 0 < p w) (hw' : p w < 1)
    (hh : hit σ u) (hm : ¬hit σ w) (he : p v = 7/9 ∧ t v = 0 ∧ σ*h v = 143/343) :
    val σ w ≤ 0 := by
  have hv : 0 < p v := by linarith [he.1]
  have hd := hit_dot hu hv hs hh he.2.1
  have hp := H.pair
  rw [he.1] at hp
  rcases special_roots (hd.symm.trans he.2.2) with hx|hx|hx
  · rw [hx] at hp; linarith
  · rw [hx] at hp
    have h₁ : p u = 8/35 := by linarith
    have h₂ : p w = 313/315 := by linarith [H.mass,he.1]
    have h₃ := H.swap.rot.pair
    rw [h₁,h₂] at h₃
    have h₄ : dot u w = -599/626 := by linarith
    have hz := hit_dot hu hw hs hh (H.flat hh.1 he.2.1 hw)
    rw [h₄] at hz
    apply (large_miss (by linarith) hw' hm).trans
    rw [hz]
    norm_num [cheb]
  · rw [hx] at hp; linarith

theorem one_hit (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hm : ¬hit σ v) (hn : ¬hit σ w) :
    val σ u + val σ v + val σ w ≤ 1 := by
  rw [val_hit hu hh]
  have hp := miss hv hv' hs hm
  have hq := miss hw hw' hs hn
  have ha := amp_bounds hu hu'
  have he := H.mass
  by_cases ht : 2/5 ≤ p u
  · linarith [ha.2.2.2.1 ht]
  have ht' := lt_of_not_ge ht
  by_cases hl : 5/6 < p v ∧ 5/6 < p w
  · have h₁ : p u < 1/3 := by linarith [hl.1,hl.2]
    have h₂ := H.cubic_bound hu' hv' hw' h₁.le
    rw [amp_small h₁]
    have h₃ := large_miss hl.1 hv' hm
    have h₄ := large_miss hl.2 hw' hn
    obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
    rcases hs with rfl|rfl <;> linarith
  have h₁ : 1/6 ≤ p u := by
    by_contra! h
    exact hl ⟨by linarith,by linarith⟩
  have h₂ := ha.2.2.1 h₁
  by_cases h₃ : val σ v ≤ 0
  · linarith
  by_cases h₄ : val σ w ≤ 0
  · linarith
  by_cases h₅ : 5/6 < p v
  · have h₆ := small_positive hw (le_of_not_gt (fun h => hl ⟨h₅,h⟩)) hn (lt_of_not_ge h₄)
    exact (h₃ (special_other H.swap.rot hs hu ht' hv hv' hh hm h₆)).elim
  have h₆ := small_positive hv (le_of_not_gt h₅) hm (lt_of_not_ge h₃)
  exact (h₄ (special_other H hs hu ht' hw hw' hh hn h₆)).elim


theorem same (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : p w < 1)
    (hh : hit σ u) (hk : hit σ v) :
    4*(p u+p v-1) = 3*p u*p v := by
  have hc := hit_dot hu hv hs hh hk.1
  rw [hk.2,cheb] at hc
  have hf : (dot u v - 1)*(2*dot u v + 1)^2 = 0 := by linarith
  have hp := H.pair
  rcases mul_eq_zero.mp hf with h|h
  · rw [show dot u v = 1 by linarith] at hp
    linarith [H.mass]
  have he := sq_eq_zero_iff.mp h
  rw [show dot u v = -1/2 by linarith] at hp
  linarith

theorem no_third (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) (ha : p u < 2/3) : ¬hit σ w := by
  intro hl
  have e₁ := same H hs hu hv hw' hh hk
  have e₂ := same H.rot hs hv hw hu' hk hl
  have e₃ := same H.rot.rot hs hw hu hv' hl hh
  have h₁ : (4-3*p v)*(p u-p w) = 0 := by linarith
  have h₂ : (4-3*p w)*(p u-p v) = 0 := by linarith
  have h₃ := (mul_eq_zero.mp h₁).resolve_left (by linarith)
  have h₄ := (mul_eq_zero.mp h₂).resolve_left (by linarith)
  linarith [H.mass]

/-- For a small first weight we control the cubic by the overlap of the
other two directions, without choosing coordinates for either direction. -/
theorem close_pair {x : ℝ} (ha : 0 < a) (ha' : a < 1/3)
    (hb : b < 1) (hr : r < 1) (hr' : 5/6 < r)
    (hm : a+b+r = 2) (he : 4*(a+b-1) = 3*a*b)
    (hd : b*r*(1+x) = 2*(1-b)*(1-r)) :
    r + 1/6 + cheb x/6 ≤ 1 := by
  have hb' : 8/9 < b := by
    nlinarith only [he,ha',mul_pos (show 0 < 1/3-a by linarith) (show 0 < 1-b by linarith)]
  have h₁ : 1-b ≤ a/3 := by nlinarith
  have h₂ : 2*a/3 ≤ 1-r := by linarith
  have h₃ : 1-r ≤ a := by linarith
  have h₄ : 2/3 ≤ b*r := by nlinarith
  have h₅ : 0 ≤ 1+x := by
    have hp : 0 < b*r*(1+x) := by rw [hd]; exact mul_pos (by linarith) (by linarith)
    exact (pos_of_mul_pos_right hp (by linarith)).le
  have h₆ : 1+x ≤ a^2 := by
    nlinarith only [hd,mul_le_mul_of_nonneg_right h₄ h₅,
      mul_le_mul h₁ h₃ (by linarith) (by linarith)]
  have h₇ : cheb x + 1 ≤ 9*(1+x) := by
    unfold cheb
    have hx : x ≤ 1 := by nlinarith
    nlinarith only [mul_nonneg h₅ (show 0 ≤ 9-(2*x-1)^2 by nlinarith)]
  nlinarith

theorem neutral (hu : 0 < p u) (hv : p u ≤ 5/6) (hr : p u ≠ 7/9)
    (hh : ¬hit σ u) : val σ u ≤ 0 := by
  by_contra! he
  exact hr (small_positive hu hv hh he).1


theorem sorted_weights (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    (hm : a+b+r = 2) (he : 4*(a+b-1) = 3*a*b) :
    (a = 2/3 ∧ b = 2/3 ∧ r = 2/3) ∨ (a < 2/3 ∧ 2/3 < b ∧
      (a < 1/3 → 7/9 < r) ∧ (a = 1/3 → b = 8/9 ∧ r = 7/9) ∧
      (1/3 < a → r < 7/9 ∧ r + (1+a)/6 ≤ 1)) := by
  have h₁ : a ≤ 2/3 := by
    by_contra! h
    nlinarith only [he,mul_nonneg (show 0 ≤ 4-3*a by linarith) (sub_nonneg.mpr hab),
      mul_pos (show 0 < 3*a-2 by linarith) (show 0 < 2-a by linarith)]
  rcases h₁.eq_or_lt with h|h
  · rw [h] at he; left; exact ⟨h,by linarith,by linarith⟩
  have h₂ : 2/3 < b := by
    by_contra! h'
    nlinarith only [he,h,mul_nonneg (show 0 ≤ 4-3*a by linarith)
      (sub_nonneg.mpr h')]
  have h₃ : (4-3*a)*(r-7/9) = (1/3-a)*(8/3-3*a) := by
    rw [show r = 2-a-b by linarith]; linarith
  have h₄ : 0 < 4-3*a := by linarith
  have h₅ : 0 < 8/3-3*a := by linarith
  right
  refine ⟨h,h₂,?_,?_,?_⟩
  · intro ht
    exact sub_pos.mp (pos_of_mul_pos_right (h₃.symm ▸ mul_pos (sub_pos.mpr ht) h₅) h₄.le)
  · intro ht
    rw [ht] at he
    exact ⟨by linarith,by linarith⟩
  intro ht
  constructor
  · have hn : (4-3*a)*(r-7/9) < 0 := by rw [h₃]; exact mul_neg_of_neg_of_pos (by linarith) h₅
    exact sub_neg.mp (neg_of_mul_neg_right hn h₄.le)
  have hp : 0 ≤ (4-3*a)*(1-(r+(1+a)/6)) := by
    rw [show r = 2-a-b by linarith]
    linarith only [he,mul_nonneg (show 0 ≤ 3*a-1 by linarith) (show 0 ≤ 4-5*a by linarith)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp h₄)

theorem two_hits (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) (hab : p u ≤ p v) :
    val σ u + val σ v + val σ w ≤ 1 := by
  rw [val_hit hu hh,val_hit hv hk]
  have he := same H hs hu hv hw' hh hk
  have hm := H.mass
  rcases sorted_weights hu hv' hab hm he with ⟨h₁,h₂,h₃⟩|⟨ha,hb,hl,hc,hr⟩
  · by_cases hn : hit σ w
    · rw [val_hit hw hn,h₁,h₂,h₃]; norm_num [amp,bonus]
    rw [h₁,h₂]
    norm_num [amp,bonus]
    linarith [miss hw hw' hs hn]
  have hn := no_third H hs hu hv hw hu' hv' hw' hh hk ha
  have hd := hit_dot hv hw hs hk (H.flat hh.1 hk.1 hw)
  have hp := H.rot.pair
  rw [amp_large hb hv']
  rcases lt_trichotomy (p u) (1/3) with ht|ht|ht
  · rw [amp_small ht]
    by_cases hq : p w ≤ 5/6
    · linarith [neutral hw hq (hl ht).ne' hn]
    have h₁ := close_pair hu ht hv' hw' (lt_of_not_ge hq) hm he hp
    have h₂ := large_miss (lt_of_not_ge hq) hw' hn
    linarith
  · obtain ⟨h₁,h₂⟩ := hc ht
    rw [h₁,h₂] at hp
    have h₃ : dot v w = -13/14 := by linarith
    rw [h₃] at hd
    rw [ht,h₁,val,hd,h₂,H.flat hh.1 hk.1 hw]
    norm_num [score,amp,bonus,cheb]
    split <;> norm_num
  obtain ⟨h₁,h₂⟩ := hr ht
  have h₃ := neutral hw (by linarith) h₁.ne hn
  rw [amp,if_neg hu'.ne,bonus,if_neg (not_lt.mpr ht.le),if_neg ht.ne',if_pos ha]
  linarith


theorem interior_two (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < p u) (hv : 0 < p v) (hw : 0 < p w)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1)
    (hh : hit σ u) (hk : hit σ v) :
    val σ u + val σ v + val σ w ≤ 1 := by
  rcases le_total (p u) (p v) with h|h
  · exact two_hits H hs hu hv hw hu' hv' hw' hh hk h
  rw [add_comm (val σ u)]
  exact two_hits H.swap hs hv hu hw hv' hu' hw' hk hh h

/-- Orient the cubic by a sign and count only positive hits. Negative hits
are bounded from above by the same estimates as ordinary misses. -/
theorem interior (H : Triple u v w) (hs : σ = 1 ∨ σ = -1)
    (hu' : p u < 1) (hv' : p v < 1) (hw' : p w < 1) :
    val σ u + val σ v + val σ w ≤ 1 := by
  have hu : 0 < p u := by linarith [H.mass]
  have hv : 0 < p v := by linarith [H.mass]
  have hw : 0 < p w := by linarith [H.mass]
  by_cases a : hit σ u
  · by_cases b : hit σ v
    · exact interior_two H hs hu hv hw hu' hv' hw' a b
    by_cases c : hit σ w
    · linarith only [interior_two H.rot.rot hs hw hu hv hw' hu' hv' c a]
    exact one_hit H hs hu hv hw hu' hv' hw' a b c
  by_cases b : hit σ v
  · by_cases c : hit σ w
    · linarith only [interior_two H.rot hs hv hw hu hv' hw' hu' b c]
    linarith only [one_hit H.rot hs hv hw hu hv' hw' hu' b c a]
  by_cases c : hit σ w
  · linarith only [one_hit H.rot.rot hs hw hu hv hw' hu' hv' c a b]
  linarith only [miss hu hu' hs a,miss hv hv' hs b,miss hw hw' hs c]

theorem test_anti (H : Triple u v w) (hu : p u = 1) (hv : 0 < p v) :
    test v = -score (p v) (t u) (h u) := by
  obtain ⟨hz,ht⟩ := H.anti hu hv
  have hh : h v = -h u := by rw [h,h,hz,show (-z u)^3 = -(z u ^ 3) by ring,Complex.neg_re]
  simp only [test,val,one_mul,ht,hh,score_neg]
  simp [score]

theorem pure (H : Triple u v w) (hu : p u = 1) :
    |test u + test v + test w| ≤ 1 := by
  have he : p v + p w = 1 := by linarith [H.mass]
  have hu' : test u = score 1 (t u) (h u) := by simp [test,val,hu]
  rcases (p_nonneg v).eq_or_lt with hv|hv
  · have hw : p w = 1 := by linarith
    rw [hu',test_anti H.swap.rot hu (by linarith),hw,
      show test v = 0 from val_zero hv.symm]
    simp
  rcases (p_nonneg w).eq_or_lt with hw|hw
  · have hq : p v = 1 := by linarith
    rw [hu',test_anti H hu hv,hq,show test w = 0 from val_zero hw.symm]
    simp
  have hv' : p v < 1 := by linarith
  have hw' : p w < 1 := by linarith
  by_cases hh : t u = 0 ∧ |h u| = 1
  · rw [hu',test_anti H hu hv,test_anti H.swap.rot hu hw]
    simp only [score,hh,and_self,if_true,hv.ne',hw.ne',one_ne_zero,if_false]
    rw [show amp 1 = 13/6 by norm_num [amp],show amp (p w) = 7/6-amp (p v) by
      linarith [amp_pair hv hw he]]
    convert hh.2.le using 2
    ring
  have aux {x y : Row} (G : Triple u x y) (hx : 0 < p x) (hx' : p x < 1) :
      |test x| ≤ 1/6 := by
    obtain ⟨hz,ht⟩ := G.anti hu hx
    have he' : h x = -h u := by rw [h,h,hz,show (-z u)^3 = -(z u ^ 3) by ring,Complex.neg_re]
    have hn : ¬hit 1 x := by
      intro h
      apply hh
      exact ⟨by linarith [h.1],by rw [show Triangles.h u = -1 by linarith [h.2]]; norm_num⟩
    have hm : ¬hit (-1) x := by
      intro h
      apply hh
      exact ⟨by linarith [h.1],by rw [show Triangles.h u = 1 by linarith [h.2]]; norm_num⟩
    have hl := miss hx hx' (Or.inr rfl) hm
    rw [reflected] at hl
    exact abs_le.mpr ⟨by linarith,miss hx hx' (Or.inl rfl) hn⟩
  rw [hu',show score 1 (t u) (h u) = 0 by simp [score,hh],zero_add]
  linarith only [abs_add_le (test v) (test w),aux H hv hv',aux H.swap.rot hw hw']

theorem triple_bound (H : Triple u v w) :
    |test u + test v + test w| ≤ 1 := by
  rcases H.one.eq_or_lt with hu|hu
  · exact pure H hu
  rcases H.two.eq_or_lt with hv|hv
  · rw [add_comm (test u)]; exact pure H.swap hv
  rcases H.three.eq_or_lt with hw|hw
  · rw [add_comm _ (test w),← add_assoc]; exact pure H.rot.rot hw
  have hn := interior H (Or.inr rfl) hu hv hw
  simp only [reflected] at hn
  exact abs_le.mpr ⟨by linarith,interior H (Or.inl rfl) hu hv hw⟩

theorem frame_bound {f : Fin 3 → Row} (F : Frame univ f) :
    |∑ i, test (f i)| ≤ 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using triple_bound (triple_of_frame F)


theorem measurable_amp : Measurable amp := by
  unfold amp bonus
  have m : Measurable (fun a : ℝ => a) := measurable_id
  apply Measurable.ite (measurableSet_eq_fun m measurable_const) measurable_const
  apply Measurable.add (measurable_const.sub m)
  apply Measurable.div_const
  apply Measurable.ite (measurableSet_lt m measurable_const) measurable_const
  apply Measurable.ite (measurableSet_eq_fun m measurable_const) measurable_const
  apply Measurable.ite (measurableSet_lt m measurable_const) m
  exact Measurable.ite (measurableSet_eq_fun m measurable_const) measurable_const measurable_const

theorem measurable_score {Ω : Type*} [MeasurableSpace Ω] {a d x : Ω → ℝ}
    (mp : Measurable a) (mt : Measurable d) (mh : Measurable x) :
    Measurable (fun i => score (a i) (d i) (x i)) := by
  unfold score
  apply Measurable.ite (measurableSet_eq_fun mp measurable_const) measurable_const
  apply Measurable.ite ((measurableSet_eq_fun mt measurable_const).inter
    (measurableSet_eq_fun (continuous_abs.measurable.comp mh) measurable_const)) ((measurable_amp.comp mp).mul mh)
  apply Measurable.ite (measurableSet_eq_fun mp measurable_const) measurable_const
  apply Measurable.ite ((measurableSet_eq_fun mp measurable_const).inter
    ((measurableSet_eq_fun mt measurable_const).inter (measurableSet_eq_fun (continuous_abs.measurable.comp mh) measurable_const)))
    (mh.mul_const _)
  exact Measurable.ite (measurableSet_lt measurable_const mp) (mh.div_const _) measurable_const

theorem measurable_test : Measurable test := by
  have hc : Continuous (fun u : Row => conj u.2) := Complex.continuous_conj.comp continuous_snd
  have ht : Continuous T := continuous_const.mul (Complex.continuous_im.comp (continuous_fst.mul hc))
  have mt : Measurable t := ht.measurable.div mp
  have mh : Measurable h := Complex.continuous_re.measurable.comp (mz.pow_const 3)
  change Measurable (fun u => score (p u) (t u) (1 * h u))
  simp only [one_mul]
  exact measurable_score mp mt mh

theorem test_phase (u : Row) (w : ℂ) (hw : ‖w‖ = 1) :
    test (w*u.1,w*u.2) = test u := by
  have hc : cross (w*u.1,w*u.2) = cross u := by
    have he : w * conj w = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hw]; simp
    simp only [cross,map_mul]
    calc
      _ = (w * conj w) * (u.1 * conj u.2) := by ring
      _ = _ := by rw [he,one_mul]
  obtain ⟨hp,hz,_⟩ := invariants u w hw
  simp only [test,val,t,T,h,hp,hz,hc]

theorem test_bound (hu : p u ≤ 1) : |test u| ≤ 13/6 := by
  rcases (p_nonneg u).eq_or_lt with he|he
  · rw [test,val_zero he.symm]; norm_num
  simp only [test,val,one_mul,score,if_neg he.ne']
  split
  · rename_i hh
    rw [abs_mul,hh.2,mul_one]
    rcases hu.eq_or_lt with h|h
    · rw [h]; norm_num [amp,abs_of_pos (by norm_num : (0:ℝ) < 13/6)]
    obtain ⟨hl,hr,_⟩ := amp_bounds he h
    rw [abs_of_nonneg hl]; linarith
  split_ifs <;> simp only [abs_mul,abs_div,abs_zero] <;>
    norm_num <;> linarith [h_bound u]

theorem values_test :
    test a0 = 13/6 ∧ test a1 = 13/6 ∧ test a2 = 13/6 ∧
    test b0 = -(13/6) ∧ test b1 = -(13/6) ∧ test b2 = -(13/6) := by
  have aux (x y : ℝ) (hp : p (realRow x y) = 1) {s : ℝ} (hs : s = 1 ∨ s = -1)
      (he : f (realRow x y) = 3*s) : test (realRow x y) = 13/6*s := by
    have ht : t (realRow x y) = 0 := by simp [t,T,cross,realRow]
    rw [f,hp,show c 1 = 2 by norm_num [c]] at he
    have hh : h (realRow x y) = s := by linarith
    rcases hs with rfl|rfl <;> norm_num [test,val,score,hp,ht,hh,amp]
  obtain ⟨a,b,c,d,e,f⟩ := unit_rows
  obtain ⟨a',b',c',d',e',f'⟩ := values
  exact ⟨by simpa using aux _ _ a (Or.inl rfl) (by simpa using a'),
    by simpa using aux _ _ b (Or.inl rfl) (by simpa using b'),
    by simpa using aux _ _ c (Or.inl rfl) (by simpa using c'),
    by simpa using aux _ _ d (Or.inr rfl) (by simpa using d'),
    by simpa using aux _ _ e (Or.inr rfl) (by simpa using e'),
    by simpa using aux _ _ f (Or.inr rfl) (by simpa using f')⟩

theorem gap_test : gap test = 13/3 := by
  obtain ⟨a,b,c,d,e,f⟩ := values_test
  norm_num [gap,plus,minus,a,b,c,d,e,f]

open MeasureTheory

theorem measure_lower {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (rows : Ω → Fin 3 → Row)
    (frames : ∀ x, Frame univ (rows x))
    (lift : ∀ g : Row → ℝ, Measurable g → (∃ C : ℝ, ∀ u, p u ≤ 1 → |g u| ≤ C) →
      (∀ u : Row, ∀ w : ℂ, ‖w‖ = 1 → g (w*u.1,w*u.2) = g u) →
      (∫ x, ∑ i, g (rows x i) ∂μ) - (∫ x, ∑ i, g (rows x i) ∂ν) = gap g) :
    13/3 ≤ μ.real Set.univ + ν.real Set.univ := by
  have bound (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      |∫ x, ∑ i, test (rows x i) ∂ρ| ≤ 1 * ρ.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact frame_bound (frames x))
  have ht := lift test measurable_test ⟨13/6,fun _ hp => test_bound hp⟩ test_phase
  rw [gap_test] at ht
  linarith [(abs_le.mp (bound μ)).2,(abs_le.mp (bound ν)).1]


variable {K : Type*} [RCLike K]

def ray (x : Vec K 3) := test (project 0 1 x)

theorem ray_borel (K : Type*) [RCLike K] : Finite.BorelRay (ray (K := K)) := by
  refine ⟨?_,⟨13/6,fun _ hx => test_bound (project_bound (by decide : (0 : Fin 3) ≠ 1) hx)⟩,?_⟩
  · letI := borel (Vec K 3)
    have hc : Continuous (project (K := K) (0 : Fin 3) 1) :=
      (embed_continuous.comp (continuous_apply 0)).prodMk (embed_continuous.comp (continuous_apply 1))
    have hm := hc.borel_measurable
    rw [← BorelSpace.measurable_eq (α := Row)] at hm
    exact measurable_test.comp hm
  intro x _ w hw
  simp only [ray,project,map_mul]
  exact test_phase (project 0 1 x) (embed w) ((embed_norm w).trans hw)

theorem basis_bound {U : Square K 3} (hu : Basis U) :
    |∑ i, ray (U i)| ≤ 1 :=
  frame_bound (projected (by decide : (0 : Fin 3) ≠ 1) hu)

theorem axes_test : test (horizontal (1/2)) = 7/12 ∧ test (vertical (1/2)) = -(7/12) := by
  have hs : Real.sqrt (1/2) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  norm_num [test,val,score,h,t,z,T,X,Y,p,cross,realRow,horizontal,vertical,hs,amp,bonus]
  norm_num [pow_succ]

theorem delta_exact (K : Type*) [RCLike K] :
    IsLeast (Radii (ray (K := K))) 1 := by
  constructor
  · exact ⟨0,fun U hu => by simpa using basis_bound hu⟩
  have h₁ : test e = 13/6 := values_test.1
  have h₂ : test (turn e) = -(13/6) := by
    rw [show turn e = b0 by simp [turn,e,a0,b0,realRow]]
    exact values_test.2.2.2.1
  exact axis_radius K (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide) test (val_zero (by simp [p])) (by rw [h₁,axes_test.2]; norm_num)
    (by rw [h₂,axes_test.1]; norm_num)

def realPlane (u : Row) : Vec K 3 := plane 0 1 u.1.re u.2.re

/-- Uniform positive trine minus its perpendicular trine. -/
def tau (g : Vec K 3 → ℝ) := gap (g ∘ realPlane)

theorem plane_test (K : Type*) [RCLike K] (x y : ℝ) :
    ray (realPlane (K := K) (realRow x y)) = test (realRow x y) := by
  simp [ray,realPlane,project,plane,embed_real,realRow]

theorem tau_ray (K : Type*) [RCLike K] : tau (ray (K := K)) = 13/3 := by
  simpa only [tau,gap,plus,minus,a0,a1,a2,b0,b1,b2,Function.comp_apply,plane_test] using gap_test

theorem tau_quad (A : Square K 3) : tau (Q A) = 0 := by
  let q := quad (RCLike.re (A 0 0)) (RCLike.re (A 1 1))
    ((RCLike.re (A 0 1) + RCLike.re (A 1 0))/2) 0
  have eq (x y : ℝ) : Q A (realPlane (realRow x y)) = q (realRow x y) := by
    simp only [realPlane,realRow,Complex.ofReal_re,plane_quad (by decide : (0 : Fin 3) ≠ 1)]
    simp [q,quad,Y,cross]
    ring
  have he : plus q = minus q := (covariance _ _ _ _).1.trans (covariance _ _ _ _).2.symm
  simpa only [tau,gap,plus,minus,a0,a1,a2,b0,b1,b2,Function.comp_apply,eq] using sub_eq_zero.mpr he

theorem distance_exact (K : Type*) [RCLike K] :
    IsLeast (Errors (ray (K := K))) (13/6) := by
  constructor
  · refine ⟨fun _ _ => 0,by simp [Hermitian],fun x hx => ?_⟩
    simpa [Q,ray] using test_bound (project_bound (by decide : (0 : Fin 3) ≠ 1) hx)
  rintro R ⟨A,_,fit⟩
  have bound (x y : ℝ) (hp : p (realRow x y) = 1) :
      |(ray (K := K) ∘ realPlane) (realRow x y) - (Q A ∘ realPlane) (realRow x y)| ≤ R := by
    rw [real_mass] at hp
    apply fit
    simp only [realPlane,realRow,Complex.ofReal_re]
    exact plane_unit (by decide) hp
  have hf := tau_ray K
  have he := tau_quad A
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := unit_rows
  unfold tau gap plus minus at hf he
  simp only [a0,a1,a2,b0,b1,b2] at hf he h₁ h₂ h₃ h₄ h₅ h₆
  linarith only [hf,he,(abs_le.mp (bound _ _ h₁)).2,(abs_le.mp (bound _ _ h₂)).2,
    (abs_le.mp (bound _ _ h₃)).2,(abs_le.mp (bound _ _ h₄)).1,
    (abs_le.mp (bound _ _ h₅)).1,(abs_le.mp (bound _ _ h₆)).1]

theorem ratio_three (K : Type*) [RCLike K] : 13/6 ∈ Finite.ratios K 3 := by
  refine ⟨ray,ray_borel K,?_,?_⟩ <;> rw [(delta_exact K).csInf_eq]
  · norm_num
  · rw [(distance_exact K).csInf_eq,div_one]

theorem quotient_three (K : Type*) [RCLike K] :
    ((13/6 : ℝ) : EReal) ≤ Extrema.quotient K 3 :=
  le_sSup ⟨_,ratio_three K,rfl⟩


/-- Ordered bases with their Borel structure. -/
def Bases (K : Type*) [RCLike K] := {U : Square K 3 // Basis U}

instance : TopologicalSpace (Bases K) := inferInstanceAs (TopologicalSpace {U : Square K 3 // Basis U})
instance : MeasurableSpace (Bases K) := borel _
instance : BorelSpace (Bases K) := ⟨rfl⟩

def row (b : Bases K) (i : Fin 3) : Vec K 3 := Subtype.val b i

theorem row_basis (b : Bases K) : Basis (row b) := Subtype.property b

def basisSum (g : Vec K 3 → ℝ) (b : Bases K) := ∑ i, g (row b i)

theorem sum_measurable {g : Vec K 3 → ℝ} (hg : Finite.BorelRay g) :
    Measurable (basisSum g) := by
  letI := borel (Vec K 3)
  apply Finset.measurable_sum
  intro i _
  have hc : Continuous (fun b : Bases K => row b i) :=
    (continuous_apply i).comp (continuous_subtype_val (p := Basis (K := K) (d := 3)))
  exact hg.1.comp hc.borel_measurable

theorem sum_integrable {g : Vec K 3 → ℝ} (hg : Finite.BorelRay g)
    (μ : Measure (Bases K)) [IsFiniteMeasure μ] : Integrable (basisSum g) μ := by
  obtain ⟨C,hC⟩ := hg.2.1
  apply (integrable_const (∑ _i : Fin 3, C)).mono' (sum_measurable hg).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro b
  rw [Real.norm_eq_abs]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => hC _ (row_unit (row_basis b) i)))

/-- A difference of two finite positive laws lifts the double trine if its
basis marginal agrees on all bounded Borel ray functions. No separation
or continuity assumption is imposed on the witness. -/
def Lifts (μ ν : Measure (Bases K)) : Prop :=
  ∀ g : Vec K 3 → ℝ, Finite.BorelRay g →
    (∫ b, basisSum g b ∂μ) - (∫ b, basisSum g b ∂ν) = tau g

def mass {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) := μ.real Set.univ + ν.real Set.univ

/-- The infimum allows all positive decompositions, including Jordan parts. -/
def costs (K : Type*) [RCLike K] : Set ℝ :=
  {c | ∃ μ ν : Measure (Bases K), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    Lifts μ ν ∧ mass μ ν = c}

def cost (K : Type*) [RCLike K] : EReal := sInf ((fun c : ℝ => (c : EReal)) '' costs K)

theorem lift_lower {μ ν : Measure (Bases K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hl : Lifts μ ν) : 13/3 ≤ mass μ ν := by
  have bound (ρ : Measure (Bases K)) [IsFiniteMeasure ρ] :
      |∫ b, basisSum ray b ∂ρ| ≤ 1 * ρ.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact basis_bound (row_basis b))
  have ht := hl ray (ray_borel K)
  rw [tau_ray] at ht
  unfold mass
  linarith [(abs_le.mp (bound μ)).2,(abs_le.mp (bound ν)).1]

/-- Lower bound in the bounded Borel ray formulation. -/
theorem cost_lower (K : Type*) [RCLike K] : ((13/3 : ℝ) : EReal) ≤ cost K := by
  apply le_sInf
  rintro _ ⟨_,⟨μ,ν,hμ,hν,hl,rfl⟩,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (lift_lower hl)

abbrev MatrixSpace := Square ℂ 3

/-- Real and complex rays are represented by their rank-one matrices. -/
def projector (x : Vec K 3) : MatrixSpace :=
  fun i j => embed (x i) * conj (embed (x j))

theorem continuous_projector : Continuous (projector (K := K)) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (embed_continuous.comp (continuous_apply i)).mul
      (Complex.continuous_conj.comp (embed_continuous.comp (continuous_apply j)))

theorem projector_phase (x : Vec K 3) (w : K) (hw : ‖w‖ = 1) :
    projector (fun i => w*x i) = projector x := by
  have he : embed w * conj (embed w) = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,embed_norm,hw]; simp
  funext i j
  simp only [projector,map_mul]
  calc
    _ = (embed w * conj (embed w)) * (embed (x i) * conj (embed (x j))) := by ring
    _ = _ := by rw [he,one_mul]

def weight (M : MatrixSpace) := (M 0 0).re + (M 1 1).re
def longitude (M : MatrixSpace) : ℂ :=
  ⟨((M 0 0).re - (M 1 1).re) / weight M, 2*(M 0 1).re / weight M⟩
def latitude (M : MatrixSpace) := 2*(M 0 1).im / weight M

def detector (M : MatrixSpace) :=
  score (weight M) (latitude M) (longitude M ^ 3).re

theorem detector_projector (x : Vec K 3) : detector (projector x) = ray x := by
  have diag (i : Fin 3) : (projector x i i).re = ‖embed (x i)‖ ^ 2 := by
    simp only [projector,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [detector,longitude,latitude,weight,diag,ray,test,val,h,one_mul,
    t,z,X,Y,T,p,cross,project]
  rfl

theorem measurable_detector : Measurable detector := by
  have hr (i j : Fin 3) : Continuous (fun M : MatrixSpace => (M i j).re) := by fun_prop
  have hi : Continuous (fun M : MatrixSpace => (M 0 1).im) := by fun_prop
  have mw : Measurable weight := ((hr 0 0).add (hr 1 1)).measurable
  have mt : Measurable latitude := (measurable_const.mul hi.measurable).div mw
  have ml : Measurable longitude := by
    have he : longitude = fun M =>
        ((((M 0 0).re - (M 1 1).re) / weight M : ℝ) : ℂ) +
        ((2*(M 0 1).re / weight M : ℝ) : ℂ) * Complex.I := by
      funext M; apply Complex.ext <;> simp [longitude]
    rw [he]
    exact (Complex.continuous_ofReal.measurable.comp
      (((hr 0 0).sub (hr 1 1)).measurable.div mw)).add
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (hr 0 1).measurable).div mw)).mul_const _)
  have mh : Measurable (fun M => (longitude M ^ 3).re) :=
    Complex.continuous_re.measurable.comp (ml.pow_const 3)
  exact measurable_score mw mt mh

def coordinate (i : Fin 3) (b : Bases K) := projector (row b i)

theorem coordinate_measurable (i : Fin 3) : Measurable (coordinate (K := K) i) := by
  have hc : Continuous (fun b : Bases K => row b i) :=
    (continuous_apply i).comp (continuous_subtype_val (p := Basis (K := K) (d := 3)))
  exact (continuous_projector.comp hc).measurable

def marginal (μ : Measure (Bases K)) : Measure MatrixSpace :=
  ∑ i : Fin 3, μ.map (coordinate i)

theorem marginal_integral (μ : Measure (Bases K)) [IsFiniteMeasure μ] :
    Integrable detector (marginal μ) ∧
    (∫ M, detector M ∂marginal μ) = ∫ b, basisSum ray b ∂μ := by
  have hi (i : Fin 3) : Integrable (detector ∘ coordinate i) μ := by
    apply (integrable_const (13/6 : ℝ)).mono'
      (measurable_detector.comp (coordinate_measurable i)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro b
    rw [Real.norm_eq_abs,Function.comp_apply,coordinate,detector_projector]
    exact test_bound (project_bound (by decide : (0 : Fin 3) ≠ 1) (row_unit (row_basis b) i))
  have hm (i : Fin 3) : Integrable detector (μ.map (coordinate i)) :=
    (integrable_map_measure measurable_detector.aestronglyMeasurable
      (coordinate_measurable i).aemeasurable).mpr (hi i)
  refine ⟨integrable_finset_sum_measure.mpr (fun i _ => hm i),?_⟩
  unfold marginal
  rw [integral_finset_sum_measure (fun i _ => hm i)]
  have hsum : basisSum (ray (K := K)) = fun b => ∑ i : Fin 3, (detector ∘ coordinate i) b := by
    funext b
    simp only [basisSum,Function.comp_apply,coordinate,detector_projector]
  rw [hsum,integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map (coordinate_measurable i).aemeasurable measurable_detector.aestronglyMeasurable

open scoped ENNReal

def atom (u : Row) := Measure.dirac (projector (realPlane (K := ℝ) u))

def triangle (u v w : Row) : Measure MatrixSpace :=
  (3 : ℝ≥0∞)⁻¹ • (atom u + atom v + atom w)

theorem triangle_prob (u v w : Row) : IsProbabilityMeasure (triangle u v w) := by
  constructor
  simp only [triangle,atom,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul]
  rw [show (1:ℝ≥0∞)+1+1 = 3 by norm_num,ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]

theorem triangle_integral (u v w : Row) :
    Integrable detector (triangle u v w) ∧
    (∫ M, detector M ∂triangle u v w) =
      (ray (realPlane (K := ℝ) u) + ray (realPlane (K := ℝ) v) + ray (realPlane (K := ℝ) w))/3 := by
  have hi (x : Row) : Integrable detector (atom x) := integrable_dirac
  refine ⟨(((hi u).add_measure (hi v)).add_measure (hi w)).smul_measure (by simp),?_⟩
  rw [triangle,integral_smul_measure,integral_add_measure ((hi u).add_measure (hi v)) (hi w),
    integral_add_measure (hi u) (hi v)]
  simp [atom,detector_projector]
  ring

def positiveTrine := triangle a0 a1 a2
def negativeTrine := triangle b0 b1 b2

/-- Equality of the full matrix-valued-ray marginals, not merely their moments. -/
def MarginalLift (μ ν : Measure (Bases K)) : Prop :=
  marginal μ + negativeTrine = marginal ν + positiveTrine

theorem marginal_pairing {μ ν : Measure (Bases K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hl : MarginalLift μ ν) :
    (∫ b, basisSum ray b ∂μ) - (∫ b, basisSum ray b ∂ν) = 13/3 := by
  unfold MarginalLift positiveTrine negativeTrine at hl
  have eq := congrArg (fun ρ : Measure MatrixSpace => ∫ M, detector M ∂ρ) hl
  obtain ⟨hp,ep⟩ := marginal_integral μ
  obtain ⟨hm,em⟩ := marginal_integral ν
  obtain ⟨ht,et⟩ := triangle_integral a0 a1 a2
  obtain ⟨hu,eu⟩ := triangle_integral b0 b1 b2
  dsimp only at eq
  rw [integral_add_measure hp hu,integral_add_measure hm ht,ep,em,eu,et] at eq
  have he := tau_ray ℝ
  simp only [tau,gap,plus,minus,Function.comp_apply] at he
  linarith only [eq,he]

/-- Dual total variation of a signed law, independent of the chosen
positive decomposition. -/
def variation {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) : EReal :=
  sSup ((fun c : ℝ => (c : EReal)) '' {c | ∃ F : Ω → ℝ, Measurable F ∧
    (∀ b, |F b| ≤ 1) ∧ c = (∫ b, F b ∂μ) - (∫ b, F b ∂ν)})

theorem variation_le_mass {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    variation μ ν ≤ (mass μ ν : EReal) := by
  apply sSup_le
  rintro _ ⟨_,⟨F,_,hF,rfl⟩,rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  have bound (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      |∫ b, F b ∂ρ| ≤ 1 * ρ.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact hF b)
  unfold mass
  linarith [(abs_le.mp (bound μ)).2,(abs_le.mp (bound ν)).1]

theorem marginal_lower {μ ν : Measure (Bases K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hl : MarginalLift μ ν) : ((13/3 : ℝ) : EReal) ≤ variation μ ν :=
  le_sSup ⟨_,⟨basisSum ray,sum_measurable (ray_borel K),
    fun b => basis_bound (row_basis b),(marginal_pairing hl).symm⟩,rfl⟩

def projectiveCost (K : Type*) [RCLike K] : EReal :=
  sInf {c | ∃ μ ν : Measure (Bases K), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    MarginalLift μ ν ∧ variation μ ν = c}

/-- Lower bound with exact equality of projector measures and dual variation. -/
theorem projectiveCost_lower (K : Type*) [RCLike K] :
    ((13/3 : ℝ) : EReal) ≤ projectiveCost K := by
  apply le_sInf
  rintro _ ⟨μ,ν,hμ,hν,hl,rfl⟩
  exact marginal_lower hl

/-- On mutually singular parts the dual norm is exactly Jordan mass. -/
theorem variation_of_singular {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hs : Measure.MutuallySingular μ ν) :
    variation μ ν = (mass μ ν : EReal) := by
  classical
  apply le_antisymm (variation_le_mass μ ν)
  obtain ⟨s,hs,hμ,hν⟩ := hs
  let F (b : Ω) : ℝ := if b ∈ s then -1 else 1
  have h₁ : F =ᶠ[ae μ] (fun _ => (1 : ℝ)) := by
    have h : ∀ᵐ b ∂μ, b ∈ sᶜ := Filter.eventually_mem_set.mpr
      (mem_ae_iff.mpr (by rw [compl_compl,hμ]))
    exact h.mono (fun b hb => if_neg hb)
  have h₂ : F =ᶠ[ae ν] (fun _ => (-1 : ℝ)) := by
    have h : ∀ᵐ b ∂ν, b ∈ s := Filter.eventually_mem_set.mpr (mem_ae_iff.mpr hν)
    exact h.mono (fun b hb => if_pos hb)
  refine le_sSup ⟨_,⟨F,Measurable.ite hs measurable_const measurable_const,?_,?_⟩,rfl⟩
  · intro b
    unfold F
    split <;> norm_num
  rw [integral_congr_ae h₁,integral_congr_ae h₂,integral_const,integral_const]
  simp [mass]

theorem trines_singular : Measure.MutuallySingular positiveTrine negativeTrine := by
  let S : Set MatrixSpace := {M | detector M < 0}
  have hs : MeasurableSet S := measurableSet_lt measurable_detector measurable_const
  refine ⟨S,hs,?_,?_⟩
  · have aux (x y : ℝ) (he : test (realRow x y) = 13/6) : atom (realRow x y) S = 0 := by
      have hn : projector (realPlane (K := ℝ) (realRow x y)) ∉ S := by
        change ¬detector _ < 0
        rw [detector_projector,plane_test,he]
        norm_num
      rw [atom,Measure.dirac_apply' _ hs,Set.indicator_of_not_mem hn]
    obtain ⟨ha,hb,hc,_⟩ := values_test
    simp only [a0,a1,a2] at ha hb hc
    simp only [positiveTrine,triangle,Measure.smul_apply,Measure.add_apply,a0,a1,a2,
      aux _ _ ha,aux _ _ hb,aux _ _ hc,add_zero,smul_zero]
  have aux (x y : ℝ) (he : test (realRow x y) = -(13/6)) : atom (realRow x y) Sᶜ = 0 := by
    have hn : projector (realPlane (K := ℝ) (realRow x y)) ∉ Sᶜ := by
      apply not_not.mpr
      change detector _ < 0
      rw [detector_projector,plane_test,he]
      norm_num
    rw [atom,Measure.dirac_apply' _ hs.compl,Set.indicator_of_not_mem hn]
  obtain ⟨_,_,_,ha,hb,hc⟩ := values_test
  simp only [b0,b1,b2] at ha hb hc
  simp only [negativeTrine,triangle,Measure.smul_apply,Measure.add_apply,b0,b1,b2,
    aux _ _ ha,aux _ _ hb,aux _ _ hc,add_zero,smul_zero]

theorem trine_variation : variation positiveTrine negativeTrine = ((2 : ℝ) : EReal) := by
  letI : IsProbabilityMeasure positiveTrine := triangle_prob _ _ _
  letI : IsProbabilityMeasure negativeTrine := triangle_prob _ _ _
  rw [variation_of_singular trines_singular]
  norm_num [mass]

end ProjectiveMomentLifting.TrineBounds
