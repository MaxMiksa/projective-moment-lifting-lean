import ProjectiveMomentLifting.Blocks
import ProjectiveMomentLifting.Grouped
import ProjectiveMomentLifting.Triangles

/-! Dimension-dependent row mixtures, operator bounds and a planar frame certificate. -/
noncomputable section
namespace ProjectiveMomentLifting.DimensionBounds
open MeasureTheory Set Blocks Grouped

/-- Values relative to the zero slot. The total and slot shapes are doubled. -/
def grid (f : ℝ → ℝ) (s i : ℕ) :=
  average f ((2*i+1:ℝ)/2) (((s:ℝ)-(2*i+1))/2) - f 0

def Elevates (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ s i : ℕ, 2*i+1 < s → (s:ℝ)*g s i =
    (2*i+1:ℝ)*g (s+2) (i+1) + ((s:ℝ)-(2*i+1))*g (s+2) i

theorem grid_elevates {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    Elevates (grid f) := by
  intro s i hi
  have hi' : 2*(i:ℝ)+1 < s := by exact_mod_cast hi
  have e := elevate (show 0 < (2*(i:ℝ)+1)/2 by positivity)
    (show 0 < ((s:ℝ)-(2*i+1))/2 by linarith) hm (fun t _ => hc t)
  unfold grid
  push_cast
  rw [show (2*((i:ℝ)+1)+1)/2 = (2*i+1)/2+1 by ring,
    show ((s:ℝ)+2-(2*((i:ℝ)+1)+1))/2 = (s-(2*i+1))/2 by ring,
    show ((s:ℝ)+2-(2*i+1))/2 = (s-(2*i+1))/2+1 by ring]
  linear_combination 2*e

/-- A row consists of n copies of the first shape and the displayed remaining slots. -/
def Rows (d : ℕ) (g : ℕ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ (s n : ℕ) (l : List ℕ), n+l.length ≤ d → 2 ≤ n+l.length →
    3*n + (l.map (fun i => 2*i+1)).sum = s →
    (n:ℝ)*g s 1 + (l.map (g s)).sum ≤ B

private theorem two_levels {d : ℕ} (hd : 4 ≤ d) {g : ℕ → ℕ → ℝ}
    (he : Elevates g) :
    ((d:ℝ)+2)*g (d+2) 1 = 3*g (d+4) 2 + ((d:ℝ)-1)*g (d+4) 1 := by
  have e := he (d+2) 1 (by omega)
  push_cast at e
  linear_combination e

private theorem residue_one {d : ℕ} (hd : 4 ≤ d) (hr : d%3 = 1)
    {g : ℕ → ℕ → ℝ} {B : ℝ} (he : Elevates g) (h : Rows d g B) :
    ((d:ℝ)+2)*g (d+2) 1 ≤ 3*B := by
  let n := (d-1)/3
  have k : 3*(n:ℝ)+1 = d := by exact_mod_cast (show 3*n+1 = d by unfold n; omega)
  have r := h (d+4) n [2] (by simp; unfold n; omega) (by simp; unfold n; omega)
    (by norm_num; unfold n; omega)
  simp at r
  linear_combination two_levels hd he + 3*r - g (d+4) 1*k

private theorem residue_two {d : ℕ} (hd : 11 ≤ d) (hr : d%3 = 2)
    {g : ℕ → ℕ → ℝ} {B : ℝ} (he : Elevates g) (h : Rows d g B) :
    ((d:ℝ)+2)*g (d+2) 1 ≤ 3*B := by
  let n := (d-11)/3
  have k : 3*(n:ℝ)+11 = d := by exact_mod_cast (show 3*n+11 = d by unfold n; omega)
  have r := h (d+4) n [2,2,2] (by simp; unfold n; omega) (by simp)
    (by norm_num; unfold n; omega)
  have t := h (d+4) (n+5) [] (by simp; unfold n; omega) (by simp)
    (by norm_num; unfold n; omega)
  simp at r t
  linear_combination two_levels (by omega : 4 ≤ d) he + r + 2*t - g (d+4) 1*k

private theorem residue_zero {d : ℕ} (hd : 9 ≤ d) (hr : d%3 = 0)
    {g : ℕ → ℕ → ℝ} {B : ℝ} (he : Elevates g) (h : Rows d g B) :
    ((d:ℝ)+2)*g (d+2) 1 ≤ 3*B := by
  let n := (d-9)/3
  have k : 3*(n:ℝ)+9 = d := by exact_mod_cast (show 3*n+9 = d by unfold n; omega)
  have r := h (d+6) (n+1) [2,3] (by simp; unfold n; omega) (by simp)
    (by norm_num; unfold n; omega)
  have t := h (d+6) n [2,2,2] (by simp; unfold n; omega) (by simp)
    (by norm_num; unfold n; omega)
  have u := h (d+6) (n+5) [] (by simp; unfold n; omega) (by simp)
    (by norm_num; unfold n; omega)
  simp at r t u
  have h₁ := he (d+4) 1 (by omega)
  have h₂ := he (d+4) 2 (by omega)
  push_cast at h₁ h₂
  have hd' : (9:ℝ) ≤ d := by exact_mod_cast hd
  have t' := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*(d:ℝ)-7 by linarith)
  have u' := mul_le_mul_of_nonneg_left u (show 0 ≤ (d:ℝ)+4 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)+4 by positivity)
  linear_combination ((d:ℝ)+4)*two_levels (by omega : 4 ≤ d) he +
    ((d:ℝ)-1)*h₁ + 3*h₂ + 15*r + t' + u' - ((d:ℝ)+4)*g (d+6) 1*k

set_option maxHeartbeats 1200000 in
private theorem dimension_six {g : ℕ → ℕ → ℝ} {B : ℝ} (he : Elevates g) (h : Rows 6 g B) :
    8*g 8 1 ≤ 3*B := by
  have e8 : 8*g 8 1 =
      5*g 10 1 + 3*g 10 2 := by
    have a0 := he 8 1 (by decide)
    norm_num at a0
    linear_combination 8/8*a0
  have e10 : 16*g 8 1 =
      7*g 12 1 + 6*g 12 2 + 3*g 12 3 := by
    have a0 := he 10 1 (by decide)
    have a1 := he 10 2 (by decide)
    norm_num at a0 a1
    linear_combination 10/5*e8 + 5/5*a0 + 3/5*a1
  have e12 : 64*g 8 1 =
      21*g 14 1 + 21*g 14 2 + 15*g 14 3 + 7*g 14 4 := by
    have a0 := he 12 1 (by decide)
    have a1 := he 12 2 (by decide)
    have a2 := he 12 3 (by decide)
    norm_num at a0 a1 a2
    linear_combination 12/3*e10 + 7/3*a0 + 6/3*a1 + 3/3*a2
  have e14 : 128*g 8 1 =
      33*g 16 1 + 36*g 16 2 + 30*g 16 3 + 20*g 16 4 + 9*g 16 5 := by
    have a0 := he 14 1 (by decide)
    have a1 := he 14 2 (by decide)
    have a2 := he 14 3 (by decide)
    have a3 := he 14 4 (by decide)
    norm_num at a0 a1 a2 a3
    linear_combination 14/7*e12 + 21/7*a0 + 21/7*a1 + 15/7*a2 + 7/7*a3
  have e16 : 2048*g 8 1 =
      429*g 18 1 + 495*g 18 2 + 450*g 18 3 + 350*g 18 4 + 225*g 18 5 + 99*g 18 6 := by
    have a0 := he 16 1 (by decide)
    have a1 := he 16 2 (by decide)
    have a2 := he 16 3 (by decide)
    have a3 := he 16 4 (by decide)
    have a4 := he 16 5 (by decide)
    norm_num at a0 a1 a2 a3 a4
    linear_combination 16/1*e14 + 33/1*a0 + 36/1*a1 + 30/1*a2 + 20/1*a3 + 9/1*a4
  have e18 : 4096*g 8 1 =
      715*g 20 1 + 858*g 20 2 + 825*g 20 3 + 700*g 20 4 + 525*g 20 5 + 330*g 20 6 + 143*g 20 7 := by
    have a0 := he 18 1 (by decide)
    have a1 := he 18 2 (by decide)
    have a2 := he 18 3 (by decide)
    have a3 := he 18 4 (by decide)
    have a4 := he 18 5 (by decide)
    have a5 := he 18 6 (by decide)
    norm_num at a0 a1 a2 a3 a4 a5
    linear_combination 18/9*e16 + 429/9*a0 + 495/9*a1 + 450/9*a2 + 350/9*a3 + 225/9*a4 + 99/9*a5
  have e20 : 16384*g 8 1 =
      2431*g 22 1 + 3003*g 22 2 + 3003*g 22 3 + 2695*g 22 4 + 2205*g 22 5 + 1617*g 22 6 + 1001*g 22 7 + 429*g 22 8 := by
    have a0 := he 20 1 (by decide)
    have a1 := he 20 2 (by decide)
    have a2 := he 20 3 (by decide)
    have a3 := he 20 4 (by decide)
    have a4 := he 20 5 (by decide)
    have a5 := he 20 6 (by decide)
    have a6 := he 20 7 (by decide)
    norm_num at a0 a1 a2 a3 a4 a5 a6
    linear_combination 20/5*e18 + 715/5*a0 + 858/5*a1 + 825/5*a2 + 700/5*a3 + 525/5*a4 + 330/5*a5 + 143/5*a6
  have r0 := h 22 0 [1,1,2,5] (by decide) (by decide) (by decide)
  have r1 := h 22 0 [1,1,3,4] (by decide) (by decide) (by decide)
  have r2 := h 22 0 [1,2,2,4] (by decide) (by decide) (by decide)
  have r3 := h 22 0 [1,2,3,3] (by decide) (by decide) (by decide)
  have r4 := h 22 0 [2,8] (by decide) (by decide) (by decide)
  have r5 := h 22 0 [3,7] (by decide) (by decide) (by decide)
  have r6 := h 22 0 [4,6] (by decide) (by decide) (by decide)
  have r7 := h 22 0 [5,5] (by decide) (by decide) (by decide)
  norm_num at r0 r1 r2 r3 r4 r5 r6 r7
  linear_combination 1/2048*e20 +
    107/2048*r0 + 276/2048*r1 + 802/2048*r2 + 863/2048*r3 + 429/2048*r4 + 1001/2048*r5 + 1617/2048*r6 + 1049/2048*r7

set_option maxHeartbeats 1200000 in
private theorem dimension_eight {g : ℕ → ℕ → ℝ} {B : ℝ} (he : Elevates g) (h : Rows 8 g B) :
    10*g 10 1 ≤ 3*B := by
  have e10 : 10*g 10 1 =
      7*g 12 1 + 3*g 12 2 := by
    have a0 := he 10 1 (by decide)
    norm_num at a0
    linear_combination 10/10*a0
  have e12 : 40*g 10 1 =
      21*g 14 1 + 14*g 14 2 + 5*g 14 3 := by
    have a0 := he 12 1 (by decide)
    have a1 := he 12 2 (by decide)
    norm_num at a0 a1
    linear_combination 12/3*e10 + 7/3*a0 + 3/3*a1
  have e14 : 80*g 10 1 =
      33*g 16 1 + 27*g 16 2 + 15*g 16 3 + 5*g 16 4 := by
    have a0 := he 14 1 (by decide)
    have a1 := he 14 2 (by decide)
    have a2 := he 14 3 (by decide)
    norm_num at a0 a1 a2
    linear_combination 14/7*e12 + 21/7*a0 + 14/7*a1 + 5/7*a2
  have e16 : 1280*g 10 1 =
      429*g 18 1 + 396*g 18 2 + 270*g 18 3 + 140*g 18 4 + 45*g 18 5 := by
    have a0 := he 16 1 (by decide)
    have a1 := he 16 2 (by decide)
    have a2 := he 16 3 (by decide)
    have a3 := he 16 4 (by decide)
    norm_num at a0 a1 a2 a3
    linear_combination 16/1*e14 + 33/1*a0 + 27/1*a1 + 15/1*a2 + 5/1*a3
  have e18 : 2560*g 10 1 =
      715*g 20 1 + 715*g 20 2 + 550*g 20 3 + 350*g 20 4 + 175*g 20 5 + 55*g 20 6 := by
    have a0 := he 18 1 (by decide)
    have a1 := he 18 2 (by decide)
    have a2 := he 18 3 (by decide)
    have a3 := he 18 4 (by decide)
    have a4 := he 18 5 (by decide)
    norm_num at a0 a1 a2 a3 a4
    linear_combination 18/9*e16 + 429/9*a0 + 396/9*a1 + 270/9*a2 + 140/9*a3 + 45/9*a4
  have e20 : 10240*g 10 1 =
      2431*g 22 1 + 2574*g 22 2 + 2145*g 22 3 + 1540*g 22 4 + 945*g 22 5 + 462*g 22 6 + 143*g 22 7 := by
    have a0 := he 20 1 (by decide)
    have a1 := he 20 2 (by decide)
    have a2 := he 20 3 (by decide)
    have a3 := he 20 4 (by decide)
    have a4 := he 20 5 (by decide)
    have a5 := he 20 6 (by decide)
    norm_num at a0 a1 a2 a3 a4 a5
    linear_combination 20/5*e18 + 715/5*a0 + 715/5*a1 + 550/5*a2 + 350/5*a3 + 175/5*a4 + 55/5*a5
  have r0 := h 22 0 [1,1,2,5] (by decide) (by decide) (by decide)
  have r1 := h 22 0 [1,1,3,4] (by decide) (by decide) (by decide)
  have r2 := h 22 0 [1,2,2,4] (by decide) (by decide) (by decide)
  have r3 := h 22 0 [1,2,3,3] (by decide) (by decide) (by decide)
  have r5 := h 22 0 [3,7] (by decide) (by decide) (by decide)
  have r6 := h 22 0 [4,6] (by decide) (by decide) (by decide)
  have r7 := h 22 0 [5,5] (by decide) (by decide) (by decide)
  norm_num at r0 r1 r2 r3  r5 r6 r7
  linear_combination 1/1024*e20 +
    107/1024*r0 + 276/1024*r1 + 802/1024*r2 + 863/1024*r3 + 143/1024*r5 + 462/1024*r6 + 419/1024*r7

theorem integer_rows {d : ℕ} (hd : 4 ≤ d) (h5 : d ≠ 5)
    {g : ℕ → ℕ → ℝ} {B : ℝ} (he : Elevates g) (h : Rows d g B) :
    ((d:ℝ)+2)*g (d+2) 1 ≤ 3*B := by
  by_cases h6 : d = 6
  · subst d
    norm_num
    exact dimension_six he h
  by_cases h8 : d = 8
  · subst d
    norm_num
    exact dimension_eight he h
  rcases (show d%3 = 0 ∨ d%3 = 1 ∨ d%3 = 2 by omega) with r | r | r
  · exact residue_zero (by omega) r he h
  · exact residue_one hd r he h
  · exact residue_two (by omega) r he h

/-- An unnormalized simplex test, with zero columns already evaluated. -/
def SimplexTest (d : ℕ) (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ l : List ℝ, l.length ≤ d → (∀ x ∈ l, 0 ≤ x) → l.sum = 1 →
    (l.map f).sum + ((d:ℝ)-l.length)*f 0 ≤ B

theorem five_test {f : ℝ → ℝ} (hm : Measurable f) {C B : ℝ}
    (hc : ∀ t, |f t| ≤ C) (hs : SimplexTest 5 f B) :
    pairValue f + 3*f 0 ≤ B ∧ tripleValue f + 2*f 0 ≤ B := by
  constructor
  · have hi : IntervalIntegrable (fun t => (f t + f (1-t)) * (R t/4)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have h : Integrable (fun t => R t/4) interval :=
        ((R_cont.div_const 4).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      exact h.bdd_mul (show Measurable (fun t => f t + f (1-t)) by fun_prop).aestronglyMeasurable
        ⟨C+C, fun t => by rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add (hc _) (hc _))⟩
    have k := intervalIntegral.integral_mono_on zero_le_one hi
      (((R_cont.div_const 4).intervalIntegrable 0 1).const_mul (B-3*f 0)) (by
        intro t ht
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (R_nonneg ht) (by norm_num))
        have e := hs [t,1-t] (by norm_num) (by simp [ht.1, ht.2]) (by simp)
        norm_num at e
        linarith)
    rw [intervalIntegral.integral_const_mul, pair_mass] at k
    unfold pairValue
    linarith
  · have hi : Integrable (fun p => (f p.1 + f p.2 + f (1-p.1-p.2))*triangle p)
        (interval.prod interval) := by
      apply triangle_integrable.bdd_mul (show Measurable
        (fun p : ℝ × ℝ => f p.1 + f p.2 + f (1-p.1-p.2)) by fun_prop).aestronglyMeasurable
      refine ⟨C+C+C, fun p => ?_⟩
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hc _) (hc _))) (hc _))
    have k := integral_mono_ae hi (triangle_integrable.const_mul (B-2*f 0)) (by
      have h : ∀ᵐ t ∂interval, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
        Measure.quasiMeasurePreserving_snd.ae h] with p hp hq
      by_cases hlt : p.1+p.2 < 1
      · apply mul_le_mul_of_nonneg_right _ (triangle_nonneg hp.1.le hq.1.le)
        have hp' : 0 ≤ p.1 := hp.1.le
        have hq' : 0 ≤ p.2 := hq.1.le
        have e := hs [p.1,p.2,1-p.1-p.2] (by norm_num)
          (by simp [hp', hq', show 0 ≤ 1-p.1-p.2 by linarith]) (by simp)
        norm_num at e
        linarith
      · simp [triangle, hlt])
    rw [integral_const_mul, triangle_mass] at k
    unfold tripleValue
    linarith

def target (d a : ℝ) (f : ℝ → ℝ) :=
  (d-1)*f 0 + ∫ t, (Beta.K d a t + d/2) * f t ∂Beta.base d a

theorem real_marginal {d : ℕ} (hd : 4 ≤ d) {f : ℝ → ℝ}
    (hm : Measurable f) {C B : ℝ} (hc : ∀ t, |f t| ≤ C)
    (h5 : d = 5 → SimplexTest 5 f B)
    (hr : d ≠ 5 → Rows d (grid f) (B-d*f 0)) :
    target d (1/2) f ≤ 3/2*B := by
  by_cases h : d = 5
  · subst d
    obtain ⟨hp,ht⟩ := five_test hm hc (h5 rfl)
    unfold target
    push_cast
    linarith [five_marginal hm hc]
  have e := integer_rows hd h (grid_elevates hm hc) (hr h)
  unfold grid at e
  push_cast at e
  rw [show (2*(1:ℝ)+1)/2 = 3/2 by norm_num,
    show ((d:ℝ)+2-(2*1+1))/2 = (d-1)/2 by ring] at e
  rw [target, ← real_kernel (by exact_mod_cast hd)]
  linarith

/-- The trace and three unnormalized Bloch coordinates of a projected column. -/
structure Column where
  p : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def Valid (a : Column) : Prop :=
  0 < a.p ∧ a.p ≤ 1 ∧ a.x^2 + a.y^2 + a.z^2 = a.p^2

def Balanced (a b c : Column) : Prop :=
  Valid a ∧ Valid b ∧ Valid c ∧ a.p+b.p+c.p = 2 ∧
    a.x+b.x+c.x = 0 ∧ a.y+b.y+c.y = 0 ∧ a.z+b.z+c.z = 0

def FrameTest (f : Column → ℝ) (B : ℝ) : Prop :=
  ∀ a b c, Balanced a b c → |f a + f b + f c| ≤ B

abbrev Direction := ℝ × ℝ

def axis (u : Direction) (t : ℝ) : Column := ⟨t,t*u.1,t*u.2,0⟩

def opposite (u : Direction) (t : ℝ) : Column := ⟨t,-(t*u.1),-(t*u.2),0⟩

def neutral (u v : Direction) (s : ℝ) : Column :=
  ⟨5/6, (v.1-u.1)/9, (v.2-u.2)/9, s/18⟩

structure Regular (u v w : Direction) : Prop where
  u_unit : u.1^2+u.2^2 = 1
  v_unit : v.1^2+v.2^2 = 1
  w_unit : w.1^2+w.2^2 = 1
  first : u.1+v.1+w.1 = 0
  second : u.2+v.2+w.2 = 0

variable {u v w : Direction}

theorem Regular.cycle (h : Regular u v w) : Regular v w u :=
  ⟨h.v_unit,h.w_unit,h.u_unit,by linarith [h.first],by linarith [h.second]⟩

theorem Regular.flip (h : Regular u v w) : Regular v u w :=
  ⟨h.v_unit,h.u_unit,h.w_unit,by linarith [h.first],by linarith [h.second]⟩

theorem Regular.chord (h : Regular u v w) :
    (v.1-u.1)^2+(v.2-u.2)^2 = 3 := by
  have he := h.w_unit
  rw [show w.1 = -(u.1+v.1) by linarith [h.first],
      show w.2 = -(u.2+v.2) by linarith [h.second]] at he
  linear_combination 2*h.u_unit + 2*h.v_unit - he

theorem Regular.valid (h : Regular u v w) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    Valid (axis u t) ∧ Valid (opposite u t) := by
  constructor <;> refine ⟨ht,ht',?_⟩ <;> simp only [axis, opposite] <;>
    linear_combination t^2*h.u_unit

theorem Regular.neutral_valid (h : Regular u v w) {s : ℝ} (hs : s^2 = 213) :
    Valid (neutral u v s) := by
  norm_num [Valid, neutral]
  linear_combination 1/81*h.chord + 1/324*hs

theorem Regular.split (h : Regular u v w) :
    Balanced (axis u 1) (opposite u (1/3)) (opposite u (2/3)) ∧
    Balanced (opposite u 1) (axis u (1/3)) (axis u (2/3)) := by
  have a := h.valid zero_lt_one le_rfl
  have b := h.valid (t := 1/3) (by norm_num) (by norm_num)
  have c := h.valid (t := 2/3) (by norm_num) (by norm_num)
  refine ⟨⟨a.1,b.2,c.2,?_,?_,?_,?_⟩,⟨a.2,b.1,c.1,?_,?_,?_,?_⟩⟩ <;>
    simp only [axis, opposite] <;> ring

theorem Regular.equilateral (h : Regular u v w) :
    Balanced (axis u (2/3)) (axis v (2/3)) (axis w (2/3)) ∧
    Balanced (opposite u (2/3)) (opposite v (2/3)) (opposite w (2/3)) := by
  have a := h.valid (t := 2/3) (by norm_num) (by norm_num)
  have b := h.cycle.valid (t := 2/3) (by norm_num) (by norm_num)
  have c := h.cycle.cycle.valid (t := 2/3) (by norm_num) (by norm_num)
  refine ⟨⟨a.1,b.1,c.1,?_,?_,?_,?_⟩,⟨a.2,b.2,c.2,?_,?_,?_,?_⟩⟩ <;>
    simp only [axis, opposite] <;> linarith [h.first,h.second]

/-- An edge is used once at each sign. No symmetry assumption on the test is needed. -/
theorem Regular.incident (h : Regular u v w) {s : ℝ} (hs : s^2 = 213) :
    Balanced (axis u (1/3)) (neutral u v s) (neutral u w (-s)) ∧
    Balanced (opposite u (1/3)) (neutral v u (-s)) (neutral w u s) := by
  have a := h.valid (t := 1/3) (by norm_num) (by norm_num)
  have hs' : (-s)^2 = 213 := by rw [neg_sq, hs]
  refine ⟨⟨a.1,h.neutral_valid hs,h.cycle.cycle.flip.neutral_valid hs',?_,?_,?_,?_⟩,
    ⟨a.2,h.flip.neutral_valid hs',h.cycle.cycle.neutral_valid hs,?_,?_,?_,?_⟩⟩ <;>
    simp only [axis, opposite, neutral] <;> linarith [h.first,h.second]

def contrast (f : Column → ℝ) (u v w : Direction) (t : ℝ) :=
  (f (axis u t)+f (axis v t)+f (axis w t))/3 -
  (f (opposite u t)+f (opposite v t)+f (opposite w t))/3

theorem triangle_upper {f : Column → ℝ} {B : ℝ} (hf : FrameTest f B)
    (h : Regular u v w) : |contrast f u v w 1| ≤ 14/3*B := by
  have hs : (Real.sqrt 213)^2 = 213 := Real.sq_sqrt (by norm_num)
  have test : ∀ {a b c}, Balanced a b c → -B ≤ f a+f b+f c ∧ f a+f b+f c ≤ B :=
    fun {a b c} e => abs_le.mp (hf a b c e)
  have a := test h.split.1
  have b := test h.split.2
  have c := test h.cycle.split.1
  have d := test h.cycle.split.2
  have e := test h.cycle.cycle.split.1
  have k := test h.cycle.cycle.split.2
  have m := test h.equilateral.1
  have n := test h.equilateral.2
  have p := test (h.incident hs).1
  have q := test (h.incident hs).2
  have r := test (h.cycle.incident hs).1
  have s := test (h.cycle.incident hs).2
  have t := test (h.cycle.cycle.incident hs).1
  have l := test (h.cycle.cycle.incident hs).2
  unfold contrast
  rw [abs_le]
  constructor
  · linear_combination 1/3*a.1 + 1/3*b.2 + 1/3*c.1 + 1/3*d.2 + 1/3*e.1 + 1/3*k.2 +
      1/3*m.1 + 1/3*n.2 + 1/3*p.1 + 1/3*q.2 + 1/3*r.1 + 1/3*s.2 + 1/3*t.1 + 1/3*l.2
  · linear_combination 1/3*a.2 + 1/3*b.1 + 1/3*c.2 + 1/3*d.1 + 1/3*e.2 + 1/3*k.1 +
      1/3*m.2 + 1/3*n.1 + 1/3*p.2 + 1/3*q.1 + 1/3*r.2 + 1/3*s.1 + 1/3*t.2 + 1/3*l.1


open ProjectiveMomentLifting.Triangles

def column (a : Row) : Column := ⟨p a,X a,Y a,T a⟩

theorem realize {a : Column} (h : Valid a) : ∃ r, column r = a := by
  rcases a with ⟨m,x,y,z⟩
  simp only [Valid] at h
  obtain ⟨hm,_,he⟩ := h
  have hx : 0 ≤ m+x := by nlinarith [sq_nonneg y, sq_nonneg z]
  rcases hx.eq_or_lt with e | e
  · have ex : x = -m := by linarith
    have ey : y = 0 := by rw [ex] at he; nlinarith [sq_nonneg z]
    have ez : z = 0 := by rw [ex,ey] at he; nlinarith
    refine ⟨realRow 0 (Real.sqrt m), ?_⟩
    simp [column, p, X, Y, T, realRow, cross, ex, ey, ez, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hm.le]
  · let r := Real.sqrt ((m+x)/2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr' : r^2 = (m+x)/2 := Real.sq_sqrt (by linarith)
    let b : ℂ := ⟨y/(2*r),-z/(2*r)⟩
    have eb : ‖b‖^2 = (m-x)/2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [b]
      field_simp
      nlinarith [congrArg (fun u => u*(m-x)) hr']
    have er : ‖(r:ℂ)‖^2 = (m+x)/2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hr']
    refine ⟨((r:ℂ), b), ?_⟩
    simp only [column, p, X, Y, T, cross, er, eb, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, b,
      Column.mk.injEq]
    constructor
    · ring
    constructor
    · ring
    constructor <;> field_simp <;> ring

theorem balanced_frame {a b c : Row} (h : Balanced (column a) (column b) (column c)) :
    Frame Finset.univ ![a,b,c] := by
  obtain ⟨_,_,_,hp,hx,hy,hz⟩ := h
  simp only [column, p, X, Y, T] at hp hx hy hz
  constructor
  · simp [Fin.sum_univ_succ]
    linarith
  · simp [Fin.sum_univ_succ]
    linarith
  · simp [Fin.sum_univ_succ]
    apply Complex.ext <;> simp <;> linarith

def east : Direction := (1,0)
def south : Direction := (-1/2,-Real.sqrt 3/2)
def north : Direction := (-1/2,Real.sqrt 3/2)

theorem standard : Regular east south north := by
  constructor <;> norm_num [east,south,north,div_pow,Real.sq_sqrt]
  ring

theorem column_real (x y : ℝ) :
    column (realRow x y) = ⟨x^2+y^2,x^2-y^2,2*(x*y),0⟩ := by
  simp [column, realRow, p, X, Y, T, cross, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.mul_re, Complex.mul_im]

theorem standard_columns :
    column a0 = axis east 1 ∧ column a1 = axis south 1 ∧ column a2 = axis north 1 ∧
    column b0 = opposite east 1 ∧ column b1 = opposite south 1 ∧ column b2 = opposite north 1 := by
  norm_num [a0,a1,a2,b0,b1,b2,column_real,axis,opposite,east,south,north,div_pow,Real.sq_sqrt]
  all_goals repeat' first | constructor | ring

private def chooseRow (a : Column) : Row := by
  classical
  exact if a = axis east 1 then a0 else if a = axis south 1 then a1 else
    if a = axis north 1 then a2 else if a = opposite east 1 then b0 else
    if a = opposite south 1 then b1 else if a = opposite north 1 then b2 else
    if h : Valid a then Classical.choose (realize h) else (0,0)

private theorem choose_spec {a : Column} (ha : Valid a) : column (chooseRow a) = a := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := standard_columns
  unfold chooseRow
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  · exact e₁.trans h₁.symm
  · exact e₂.trans h₂.symm
  · exact e₃.trans h₃.symm
  · exact e₄.trans h₄.symm
  · exact e₅.trans h₅.symm
  · exact e₆.trans h₆.symm
  · exact Classical.choose_spec (realize ha)

private theorem choose_gap (g : Row → ℝ) :
    contrast (fun a => g (chooseRow a)) east south north 1 = gap g := by
  have h : Real.sqrt 3 / 2 ≠ -Real.sqrt 3 / 2 := by
    have : 0 < Real.sqrt 3 := by positivity
    linarith
  norm_num [contrast, chooseRow, axis, opposite, east, south, north, gap, plus, minus,
    h, Ne.symm h]

/-- The alternating fourteen-frame certificate works even for tests not invariant
under phase changes of the two-component representatives. -/
theorem complex_triangle_upper {g : Row → ℝ} {B : ℝ}
    (hg : ∀ r : Fin 3 → Row, Frame Finset.univ r → |∑ i, g (r i)| ≤ B) :
    |gap g| ≤ 14/3*B := by
  rw [← choose_gap]
  apply triangle_upper _ standard
  intro a b c h
  have q := hg ![chooseRow a,chooseRow b,chooseRow c] (balanced_frame (by
    rw [choose_spec h.1, choose_spec h.2.1, choose_spec h.2.2.1]
    exact h))
  simpa [Fin.sum_univ_succ, add_assoc] using q


section Operators
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {W : Submodule ℝ E} {one : H} {unit : E} {S : E →ₗ[ℝ] H} {d a q : ℝ}

/-- The affine functions are represented by a constant and a first moment.
The two signed branches are normalized separately. -/
structure OrbitData (X : Type*) (W : Submodule ℝ E) (one : H) (unit : E)
    (S : E →ₗ[ℝ] H) (d a : ℝ) where
  eval : X → E →ₗ[ℝ] ℝ
  separate : ∀ f g, (∀ x, eval x f = eval x g) → f = g
  latitude : E → X → ℝ → ℝ
  measurable : ∀ f x, Measurable (latitude f x)
  bounded : ∀ f x, ∃ C, ∀ t, |latitude f x t| ≤ C
  axisLaw : Law one unit
  commonLaw : Law one unit
  common : ∀ g, commonLaw.op g ∈ W
  axisMarginal : ∀ f x, eval x (axisLaw.op (S f)) =
    eval x f + (d-1)*latitude f x 0
  constant : ∀ f, ∃ c ∈ W, ∀ x, eval x c = ∫ t, latitude f x t ∂Beta.base d a
  moment : ∀ f, ∃ m ∈ W, ∀ x, eval x m = ∫ t, t*latitude f x t ∂Beta.base d a

variable (o : OrbitData X W one unit S d a)

def signedOp (P N : Law one unit) (q : ℝ) : H →L[ℝ] E :=
  (3/2+q) • P.op - q • N.op

theorem affine_integral (hd : 4 ≤ d) (ha : 0 < a) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) :
    (∫ t, (Beta.K d a t+d/2)*f t ∂Beta.base d a) =
      d*(d*a+1)*(∫ t, t*f t ∂Beta.base d a) + (d/2-d*a)*(∫ t, f t ∂Beta.base d a) := by
  have hb : 0 < (d-1)*a := mul_pos (by linarith) ha
  have ht : Integrable (fun t => t*f t) (Beta.base d a) := by
    apply Beta.bounded_integrable ha hb (measurable_id.mul hm) (C := C)
    intro t h
    rw [abs_mul, id_eq, abs_of_pos h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2.le).trans (hc t)
  have hf := Beta.bounded_integrable ha hb hm (fun t _ => hc t)
  rw [show (fun t => (Beta.K d a t+d/2)*f t) =
    fun t => d*(d*a+1)*(t*f t)+(d/2-d*a)*f t by funext t; unfold Beta.K; ring,
    integral_add (ht.const_mul _) (hf.const_mul _), integral_const_mul, integral_const_mul]

theorem OrbitData.cancel (hd : 4 ≤ d) (ha : 0 < a) (T : H →L[ℝ] E)
    (ht : ∀ f x, o.eval x (T (S f)) = target d a (o.latitude f x)) (f : E) :
    f - (o.axisLaw.op (S f) - T (S f)) ∈ W := by
  obtain ⟨c,hc,ec⟩ := o.constant f
  obtain ⟨m,hm,em⟩ := o.moment f
  have e : f - (o.axisLaw.op (S f) - T (S f)) = (d*(d*a+1)) • m + (d/2-d*a) • c := by
    apply o.separate
    intro x
    obtain ⟨C,h⟩ := o.bounded f x
    rw [map_sub, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      o.axisMarginal, ht, target, affine_integral hd ha (o.measurable f x) h, ec, em]
    ring
  rw [e]
  exact W.add_mem (W.smul_mem _ hm) (W.smul_mem _ hc)

def OrbitData.split (hd : 4 ≤ d) (ha : 0 < a) (P N : Law one unit) (hq : 0 ≤ q)
    (ht : ∀ f x, o.eval x (signedOp P N q (S f)) = target d a (o.latitude f x)) :
    Split W one S (5/2+2*q) (3+2*q) := by
  have hs : ∀ g, ‖o.axisLaw.op g - signedOp P N q g‖ ≤ (5/2+2*q)*‖g‖ := by
    intro g
    have k : ‖signedOp P N q g‖ ≤ (3/2+2*q)*‖g‖ := by
      unfold signedOp
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ 3/2+q by positivity), abs_of_nonneg hq]
      linarith [mul_le_mul_of_nonneg_left (P.bound g) (show 0 ≤ 3/2+q by positivity),
        mul_le_mul_of_nonneg_left (N.bound g) hq]
    exact (norm_sub_le _ _).trans (by linarith [o.axisLaw.bound g])
  refine { main := o.axisLaw.op - signedOp P N q
           common := (1/2:ℝ) • o.commonLaw.op
           small := hs
           total := ?_
           mass := ?_
           shared := fun g => W.smul_mem _ (o.common g)
           residual := ?_ }
  · intro g
    change ‖o.axisLaw.op g - signedOp P N q g + (1/2:ℝ) • o.commonLaw.op g‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [hs g, o.commonLaw.bound g]
  · simp only [signedOp, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      o.axisLaw.unit, P.unit, N.unit, o.commonLaw.unit]
    module
  · intro f
    rw [← sub_sub]
    exact W.sub_mem (o.cancel hd ha _ ht f) (W.smul_mem _ (o.common _))

def SelectionBound (W : Submodule ℝ E) (one : H) (S : E →ₗ[ℝ] H) (U V : ℝ) : Prop :=
  Split.quotient W one S ≤ U ∧
    (∃ R : annihilator W →ₗ[ℝ] (H →L[ℝ] ℝ), ∀ σ, R σ one = 0 ∧
      (∀ f, R σ (S f) = σ.val f) ∧ ‖R σ‖ ≤ U*‖σ.val‖) ∧
    ∀ f (b : ℝ), ∃ m ∈ W, ‖f-m‖ ≤ V*‖S f - b • one‖

theorem selection {U V : ℝ} (k : Split W one S U V) (h : 0 < U) :
    SelectionBound W one S U V :=
  ⟨k.quotient_bound h, ⟨k.lift, fun σ =>
    ⟨k.zero_mass σ, k.right_inverse σ, k.lift_bound h.le σ⟩⟩,
    fun f b => ⟨k.projection f,k.residual f,k.pointwise f b⟩⟩

theorem real_bounds (o : OrbitData X W one unit S d (1/2)) (hd : 4 ≤ d)
    (P : Law one unit) (h : ∀ f x, 3/2*o.eval x (P.op (S f)) =
      (d-1)*o.latitude f x 0 + (d+2)/2*average (o.latitude f x) (3/2) ((d-1)/2)) :
    SelectionBound W one S (5/2) 3 := by
  have k := o.split hd (by norm_num) P P (le_refl (0:ℝ)) (by
    intro f x
    simp only [signedOp, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      add_zero, zero_smul, sub_zero, map_smul, smul_eq_mul, h, target, real_kernel hd])
  norm_num at k
  exact selection k (by norm_num)

theorem complex_bounds (o : OrbitData X W one unit S d 1) (hd : 4 ≤ d)
    (P N : Law one unit) (h : ∀ f x,
      59/36*o.eval x (P.op (S f))-5/36*o.eval x (N.op (S f)) =
      (d-1)*o.latitude f x 0 + signedCount d (2/(d+1))
        (average (o.latitude f x) 1 (d+1)) (average (o.latitude f x) 2 d)
        (average (o.latitude f x) 3 (d-1))) :
    SelectionBound W one S (25/9) (59/18) := by
  have k := o.split hd zero_lt_one P N (by norm_num : (0:ℝ) ≤ 5/36) (by
    intro f x
    obtain ⟨C,hc⟩ := o.bounded f x
    simp only [signedOp, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      map_sub, map_smul, smul_eq_mul, show (3:ℝ)/2+5/36=59/36 by norm_num, h, target,
      complex_kernel hd (o.measurable f x) (fun t _ => hc t)])
  norm_num at k
  exact selection k (by norm_num)

end Operators

open ComplexConjugate ProjectiveMomentLifting.Triangles

abbrev CRow := Fin 3 → ℂ

def dotRow (x y : CRow) : ℂ := ∑ i, x i * conj (y i)

def third (x y : CRow) : CRow :=
  ![conj (x 1*y 2-x 2*y 1),conj (x 2*y 0-x 0*y 2),conj (x 0*y 1-x 1*y 0)]

theorem dot_symm (x y : CRow) : dotRow y x = conj (dotRow x y) := by
  simp [dotRow, mul_comm]

theorem third_identity (x y : CRow) :
    dotRow x (third x y) = 0 ∧ dotRow y (third x y) = 0 ∧
    dotRow (third x y) (third x y) = dotRow x x * dotRow y y - dotRow x y * dotRow y x := by
  simp [dotRow, Fin.sum_univ_succ, third]
  constructor
  · ring
  constructor <;> ring

def rows (x y z : CRow) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![x,y,z]

theorem third_unitary {x y : CRow} (hx : dotRow x x = 1) (hy : dotRow y y = 1)
    (he : dotRow x y = 0) {w : ℂ} (hw : ‖w‖ = 1) :
    rows x y (fun i => w * third x y i) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  let z := fun i => w * third x y i
  have hxy : dotRow y x = 0 := by rw [dot_symm, he, map_zero]
  obtain ⟨ha,hb,hc⟩ := third_identity x y
  have hd (a : CRow) : dotRow a z = conj w * dotRow a (third x y) := by
    simp only [dotRow, z, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  have hxz : dotRow x z = 0 := by rw [hd,ha,mul_zero]
  have hyz : dotRow y z = 0 := by rw [hd,hb,mul_zero]
  have hzx : dotRow z x = 0 := by rw [dot_symm,hxz,map_zero]
  have hzy : dotRow z y = 0 := by rw [dot_symm,hyz,map_zero]
  have hzz : dotRow z z = 1 := by
    have hh : dotRow z (third x y) = w * dotRow (third x y) (third x y) := by
      simp only [dotRow, z, Finset.mul_sum, mul_assoc]
    rw [hd, hh, hc, hx,hy,he]
    simp [mul_comm (conj w) w,Complex.mul_conj, Complex.normSq_eq_norm_sq,hw]
  rw [Matrix.mem_unitaryGroup_iff]
  change rows x y z * (rows x y z).conjTranspose = 1
  ext i j : 1
  change dotRow (![x,y,z] i) (![x,y,z] j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
  revert i j
  simp [Fin.forall_fin_succ, Matrix.one_apply,hx,hy,he,hxy,hxz,hyz,hzx,hzy,hzz]

theorem dot_self (x : CRow) : dotRow x x = ↑(∑ i, ‖x i‖^2) := by
  simp only [dotRow, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sum]

theorem complete_frame {r : Fin 3 → Row} (h : Frame Finset.univ r) :
    ∃ z : CRow, (∀ w : ℂ, ‖w‖ = 1 →
      rows (fun i => (r i).1) (fun i => (r i).2) (fun i => w*z i) ∈
        Matrix.unitaryGroup (Fin 3) ℂ) ∧ ∀ i, ‖z i‖ = Real.sqrt (1-p (r i)) := by
  let x := fun i => (r i).1
  let y := fun i => (r i).2
  have hx : dotRow x x = 1 := by rw [dot_self, show ∑ i, ‖x i‖^2 = 1 from h.first]; simp
  have hy : dotRow y y = 1 := by rw [dot_self, show ∑ i, ‖y i‖^2 = 1 from h.second]; simp
  have he : dotRow x y = 0 := h.orth
  refine ⟨third x y,fun _ hw => third_unitary hx hy he hw,?_⟩
  intro i
  have hh := third_unitary hx hy he (w := 1) norm_one
  simp only [one_mul, Matrix.mem_unitaryGroup_iff'] at hh
  have hi := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A i i) hh
  change ((rows x y (third x y)).conjTranspose * rows x y (third x y)) i i = _ at hi
  simp [Matrix.mul_apply,rows,Fin.sum_univ_succ,Complex.star_def,
    mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq] at hi
  have hr : ‖x i‖^2+(‖y i‖^2+‖third x y i‖^2) = 1 := by exact_mod_cast hi
  rw [show 1-p (r i) = ‖third x y i‖^2 by change 1-(‖x i‖^2+‖y i‖^2) = _; linarith,
    Real.sqrt_sq (norm_nonneg _)]

def circle (t : ℝ) : ℂ := Complex.exp (t*Complex.I)

theorem circle_cont : Continuous circle := by unfold circle; fun_prop

def period := 2*Real.pi

theorem period_pos : 0 < period := by unfold period; positivity

theorem circle_add (x y : ℝ) : circle (x+y) = circle x * circle y := by
  rw [circle, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl

theorem circle_period (x : ℝ) : circle (x+period) = circle x := by
  rw [circle_add]
  simp [circle, period, Complex.exp_two_pi_mul_I]

theorem integral_phase (f : ℂ → ℝ) (hf : Continuous f) (z : ℂ) :
    (∫ t in (0:ℝ)..period, f (circle t * z)) =
    ∫ t in (0:ℝ)..period, f (circle t * ↑‖z‖) := by
  let g := fun t => f (circle t * ↑‖z‖)
  have hg : Continuous g := hf.comp (circle_cont.mul continuous_const)
  have e : (fun t => f (circle t * z)) = fun t => g (t+z.arg) := by
    funext t
    unfold g
    rw [circle_add, mul_assoc, mul_comm (circle z.arg), circle, circle,
      Complex.norm_mul_exp_arg_mul_I]
  have k := intervalIntegral.integral_comp_add_right (a := 0) (b := z.arg) g period
  have hp : (fun t => g (t+period)) = g := by funext t; simp [g,circle_period]
  rw [hp,zero_add,add_comm z.arg period] at k
  rw [e, intervalIntegral.integral_comp_add_right, zero_add]
  change _ = ∫ t in (0:ℝ)..period, g t
  have h (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) a b) (hg.intervalIntegrable b c)
  linarith [h 0 z.arg (period+z.arg), h 0 period (period+z.arg)]

def phaseIntegral (f : Row → ℂ → ℝ) (r : Row) :=
  ∫ t in (0:ℝ)..period, f r (circle t * ↑(Real.sqrt (1-p r)))

theorem phase_boundary (f : Row → ℂ → ℝ) {r : Row} (h : p r = 1) :
    phaseIntegral f r = period*f r 0 := by
  simp [phaseIntegral, h, intervalIntegral.integral_const, smul_eq_mul]

/-- Full complex unitary tests. Continuity is needed only along the last coordinate. -/
theorem unitary_triangle_upper (f : Row → ℂ → ℝ) (hf : ∀ r, Continuous (f r))
    {B : ℝ} (h : ∀ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
      |∑ i, f (U 0 i,U 1 i) (U 2 i)| ≤ B) :
    |gap (fun r => f r 0)| ≤ 14/3*B := by
  have hb : ∀ r : Fin 3 → Row, Frame Finset.univ r →
      |∑ i, phaseIntegral f (r i)| ≤ B*period := by
    intro r hfr
    obtain ⟨z,hz,hn⟩ := complete_frame hfr
    have e (i : Fin 3) : phaseIntegral f (r i) =
        ∫ t in (0:ℝ)..period, f (r i) (circle t * z i) := by
      rw [integral_phase _ (hf _) (z i), hn]
      rfl
    simp_rw [e]
    have hi (i : Fin 3) (_ : i ∈ Finset.univ) :
        IntervalIntegrable (fun t => f (r i) (circle t * z i)) volume 0 period :=
      ((hf _).comp (circle_cont.mul continuous_const)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finset_sum hi, ← Real.norm_eq_abs]
    have ha : |period - 0| = period := by rw [sub_zero, abs_of_pos period_pos]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans_eq
      (congrArg (B * ·) ha)
    intro t _
    rw [Real.norm_eq_abs]
    exact h _ (hz (circle t) (Complex.norm_exp_ofReal_mul_I _))
  have k := complex_triangle_upper hb
  have e : gap (phaseIntegral f) = gap (fun r => f r 0)*period := by
    obtain ⟨ha,hb',hc,hd,he,hk⟩ := unit_rows
    unfold gap plus minus
    rw [phase_boundary f ha, phase_boundary f hb', phase_boundary f hc,
      phase_boundary f hd, phase_boundary f he, phase_boundary f hk]
    ring
  rw [e, abs_mul, abs_of_pos period_pos] at k
  exact le_of_mul_le_mul_right (by linarith) period_pos


section Simplex
variable {a s : ℝ} {f : ℝ → ℝ} {C B : ℝ}

private theorem strict_part {l : List ℝ} (hl : 2 ≤ l.length) (hp : ∀ b ∈ l, 0 < b)
    (b : ℝ) (hb : b ∈ l) : b < l.sum := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    have h : ∀ y ∈ l, 0 < y := fun y hy => hp y (by simp [hy])
    rw [List.sum_cons]
    rcases List.mem_cons.mp hb with rfl | hm
    · exact lt_add_of_pos_right _ (l.sum_pos h (by intro e; simp [e] at hl))
    · exact lt_of_le_of_lt (List.single_le_sum (fun y hy => (h y hy).le) b hm)
        (lt_add_of_pos_left _ (hp x (by simp)))

private theorem conditional_sum (ha : 0 < a) (hs : 0 < s)
    (hm : Measurable f) (hc : ∀ t, |f t| ≤ C) (l : List ℝ)
    (hp : ∀ b ∈ l, b ∈ Ioo (0:ℝ) s) :
    let g := fun x => (l.map (fun b => average (fun t => f ((1-x)*t)) b (s-b))).sum
    Integrable g (Beta.law a s) ∧
    average g a s = (l.map (fun b => average f b (a+s-b))).sum := by
  induction l with
  | nil =>
    simp [average]
  | cons b l ih =>
    have hb := hp b (by simp)
    obtain ⟨hi,he⟩ := ih (fun t ht => hp _ (by simp [ht]))
    let g := fun x => average (fun t => f ((1-x)*t)) b (s-b)
    have hk : Integrable g (Beta.law a s) := by
      haveI := Beta.probability ha hs
      haveI := Beta.probability hb.1 (sub_pos.mpr hb.2)
      have hint : Integrable (fun p : ℝ × ℝ => f ((1-p.1)*p.2))
          ((Beta.law a s).prod (Beta.law b (s-b))) := by
        apply (integrable_const C).mono' (show Measurable
          (fun p : ℝ × ℝ => f ((1-p.1)*p.2)) by fun_prop).aestronglyMeasurable
        filter_upwards with p
        exact (Real.norm_eq_abs _).trans_le (hc _)
      exact hint.integral_prod_left
    have eq := complement_product ha hb.1 (sub_pos.mpr hb.2) hm hc
    rw [add_sub_cancel, ← add_sub_assoc] at eq
    simp only [List.map_cons,List.sum_cons]
    refine ⟨hk.add hi, ?_⟩
    exact (integral_add hk hi).trans (congrArg₂ (· + ·) eq he)

theorem grouped_test (l : List ℝ) (hl : 2 ≤ l.length) (hp : ∀ b ∈ l, 0 < b)
    (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length = l.length → (∀ t ∈ x, 0 ≤ t) → x.sum = 1 →
      (x.map f).sum ≤ B) :
    (l.map (fun b => average f b (l.sum-b))).sum ≤ B := by
  induction l generalizing f B with
  | nil => simp at hl
  | cons a l ih =>
    have ha := hp a (by simp)
    have hp' : ∀ b ∈ l, 0 < b := fun b hb => hp b (by simp [hb])
    have ht := l.sum_pos hp' (by intro e; simp [e] at hl)
    haveI := Beta.probability ha ht
    have hf := Beta.bounded_integrable ha ht hm (fun t _ => hc t)
    by_cases h : 2 ≤ l.length
    · obtain ⟨hi,he⟩ := conditional_sum ha ht hm hc l
        (fun b hb => ⟨hp' b hb,strict_part h hp' b hb⟩)
      simp only [List.map_cons, List.sum_cons, add_sub_cancel_left]
      rw [← he, average, average, ← integral_add hf hi]
      refine (integral_mono_ae (hf.add hi) (integrable_const B) ?_).trans_eq (by simp)
      filter_upwards [Beta.support a l.sum] with x hx
      have hg : Measurable (fun t => f ((1-x)*t)) := by fun_prop
      change f x + _ ≤ B
      apply le_sub_iff_add_le'.mp
      apply ih h hp' hg (fun t => hc _)
      intro y hy hpy hey
      have k := hs (x :: y.map (fun t => (1-x)*t)) (by simp [hy]) (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hx.1.le
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        exact mul_nonneg (sub_nonneg.mpr hx.2.le) (hpy _ hu)) (by
          have hy' := List.sum_map_mul_left y id (1-x)
          simp only [id, List.map_id_fun, hey, mul_one] at hy'
          rw [List.sum_cons,hy']
          ring)
      simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def] at k
      exact le_sub_iff_add_le'.mpr k
    · obtain ⟨b,rfl⟩ : ∃ b, l = [b] := by
        cases l with
        | nil => simp at hl
        | cons b t =>
          have : t.length = 0 := by simp only [List.length_cons] at h; omega
          exact ⟨b,by simp [List.length_eq_zero_iff.mp this]⟩
      simp only [List.sum_cons, List.sum_nil, add_zero] at ht hf
      have hi := Beta.bounded_integrable ha ht (show Measurable (fun t => f (1-t)) by fun_prop)
        (fun t _ => hc _)
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        add_sub_cancel_left,add_sub_cancel_right]
      rw [← complement ha ht f, average, average, ← integral_add hf hi]
      haveI := Beta.probability ha ht
      refine (integral_mono_ae (hf.add hi) (integrable_const B) ?_).trans_eq (by simp)
      filter_upwards [Beta.support a b] with x hx
      simpa using hs [x,1-x] rfl (by simp [hx.1.le,hx.2.le]) (by simp)

end Simplex

def shape (i : ℕ) := (2*(i:ℝ)+1)/2

private theorem shape_sum (l : List ℕ) :
    2*(l.map shape).sum = ((l.map (fun i => 2*i+1)).sum : ℕ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,shape] at *
    push_cast at ih ⊢
    linarith

private theorem grid_sum (f : ℝ → ℝ) (s : ℕ) (l : List ℕ) :
    (l.map (grid f s)).sum =
    ((l.map shape).map (fun b => average f b (s/2-b))).sum - l.length*f 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    rw [grid,show ((s:ℝ)-(2*i+1))/2 = s/2-shape i by unfold shape; ring]
    push_cast
    unfold shape
    ring

theorem simplex_rows {d : ℕ} {f : ℝ → ℝ} {C B : ℝ} (hm : Measurable f)
    (hc : ∀ t, |f t| ≤ C) (hs : SimplexTest d f B) : Rows d (grid f) (B-d*f 0) := by
  intro s n l hd hn he
  let k := List.replicate n 1 ++ l
  have hk : k.length = n+l.length := by simp [k]
  have hh : (k.map shape).sum = s/2 := by
    have e := shape_sum k
    have h : (k.map (fun i => 2*i+1)).sum = s := by
      simp only [k,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
        smul_eq_mul, show 2*(1:ℕ)+1=3 by decide, mul_comm n 3]
      exact he
    rw [h] at e
    linarith
  have hp : ∀ b ∈ k.map shape, 0 < b := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    unfold shape
    positivity
  have h := grouped_test (k.map shape) (by simpa [hk] using hn) hp hm hc
    (B := B - ((d:ℝ)-k.length)*f 0) (by
      intro x hx hp' he'
      rw [List.length_map] at hx
      have e := hs x (by omega) hp' he'
      rw [hx] at e
      linarith)
  have eq : (k.map (grid f s)).sum = n*grid f s 1 + (l.map (grid f s)).sum := by
    simp [k,List.sum_replicate,nsmul_eq_mul]
  rw [hh] at h
  rw [← eq, grid_sum]
  linarith

/-- Only the simplex inequality is required, including in dimension five. -/
theorem real_upper {d : ℕ} (hd : 4 ≤ d) {f : ℝ → ℝ} {C B : ℝ}
    (hm : Measurable f) (hc : ∀ t, |f t| ≤ C) (hs : SimplexTest d f B) :
    target d (1/2) f ≤ 3/2*B :=
  real_marginal hd hm hc (fun h => h ▸ hs) (fun _ => simplex_rows hm hc hs)

theorem real_error {d : ℕ} (hd : 4 ≤ d) {f : ℝ → ℝ} {C B b : ℝ}
    (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B) :
    |f 1 - (d*((d:ℝ)/2+1))*(∫ t, t*f t ∂Beta.base d (1/2)) + b/2| ≤ 5/2*B := by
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
  have ha := hs [1] (by simp; omega) (by simp) (by simp)
  simp only [List.map_cons, List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add] at ha
  unfold target at h₁ h₂
  simp only [mul_neg,integral_neg] at h₂
  have e := affine_integral (d := d) (by exact_mod_cast hd) (a := 1/2) (by norm_num) hm hc
  rw [abs_le] at ha ⊢
  constructor <;> linarith

/-- A scalar orbit reduction: no selection of a measure-valued kernel is assumed. -/
theorem real_quotient {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (W : Submodule ℝ E)
    (one : H) (S : E →ₗ[ℝ] H) {d : ℕ} (hd : 4 ≤ d)
    (ev : X → E →ₗ[ℝ] ℝ) (hn : ∀ f R, 0 ≤ R → (∀ x, |ev x f| ≤ R) → ‖f‖ ≤ R)
    (he : ∃ e ∈ W, ∀ x, ev x e = 1)
    (lat : E → X → ℝ → ℝ) (hm : ∀ f x, Measurable (lat f x))
    (hc : ∀ f x, ∃ C, ∀ t, |lat f x t| ≤ C)
    (ha : ∀ f x, lat f x 1 = ev x f)
    (ht : ∀ f, ∃ m ∈ W, ∀ x, ev x m = ∫ t, t*lat f x t ∂Beta.base d (1/2))
    (hs : ∀ f x (b : ℝ) (l : List ℝ), l.length ≤ d → (∀ y ∈ l, 0 ≤ y) → l.sum = 1 →
      |(l.map (lat f x)).sum + ((d:ℝ)-l.length)*lat f x 0 - b| ≤ ‖S f - b • one‖) :
    Split.quotient W one S ≤ 5/2 := by
  unfold Split.quotient
  apply Real.sSup_le _ (by norm_num)
  rintro r ⟨f,hf,rfl⟩
  rw [div_le_iff₀ hf,mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 5/2)]
  apply le_ciInf
  intro b
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5/2),mul_comm]
  obtain ⟨e,he',he⟩ := he
  obtain ⟨m,hm',ht⟩ := ht f
  let q : W := ⟨(d*((d:ℝ)/2+1)) • m - (b/2) • e, W.sub_mem (W.smul_mem _ hm') (W.smul_mem _ he')⟩
  refine (ciInf_le (f := fun q : W => ‖f-q.val‖)
    ⟨0, by rintro _ ⟨i,rfl⟩; exact norm_nonneg _⟩ q).trans ?_
  apply hn _ _ (by positivity)
  intro x
  obtain ⟨C,h⟩ := hc f x
  have k := real_error hd (hm f x) h (hs f x b)
  rw [ha] at k
  simp only [q,map_sub,map_smul,smul_eq_mul,he,ht,mul_one]
  simpa only [sub_eq_add_neg,neg_add,neg_neg,add_assoc,add_comm,add_left_comm] using k


section SignedBlocks

def Allowed (d : ℕ) (l : List ℝ) := l.length ≤ d ∧ (∀ x ∈ l, 0 ≤ x) ∧ l.sum = 1

def cost (f : ℝ → ℝ) (l k : List ℝ) :=
  59/36*(l.map f).sum - 5/36*(k.map f).sum

def Dominated (d : ℕ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ B, (∀ l k, Allowed d l → Allowed d k → cost f l k ≤ B) → z ≤ B

def scale (f : ℝ → ℝ) (s t : ℝ) := f (s*t)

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

def value3 (f : ℝ → ℝ) (S x y z : ℝ) :=
  x*average f 1 (S-1)+y*average f 2 (S-2)+z*average f 3 (S-3)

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

theorem scale_block {S T : ℝ} (hs : 3 < S) (ht : 0 < T)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C) (x y z : ℝ) :
    Integrable (fun t => value3 (scale f t) S x y z) (Beta.law S T) ∧
    average (fun t => value3 (scale f t) S x y z) S T = value3 f (S+T) x y z := by
  obtain ⟨hi,ei⟩ := scaled_slot ht zero_lt_one (by linarith : 1 < S) hm hc
  obtain ⟨hj,ej⟩ := scaled_slot ht (by norm_num : (0:ℝ)<2) (by linarith : 2 < S) hm hc
  obtain ⟨hk,ek⟩ := scaled_slot ht (by norm_num : (0:ℝ)<3) hs hm hc
  have hij : Integrable (fun t => x*average (scale f t) 1 (S-1)+y*average (scale f t) 2 (S-2))
      (Beta.law S T) := (hi.const_mul x).add (hj.const_mul y)
  refine ⟨hij.add (hk.const_mul z),?_⟩
  unfold value3
  rw [average]
  rw [integral_add hij (hk.const_mul z),integral_add (hi.const_mul x) (hj.const_mul y),
    integral_const_mul,integral_const_mul,integral_const_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (x*·) ei) (congrArg (y*·) ej))
    (congrArg (z*·) ek)

theorem Block.join {d e : ℕ} {S T x y z u v w : ℝ}
    (hd : Block d S x y z) (he : Block e T u v w) (hs : 3 < S) (ht : 3 < T) :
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
    (((aux 1 zero_lt_one (by linarith)).const_mul u).add
      ((aux 2 (by norm_num) (by linarith)).const_mul v)).add
        ((aux 3 (by norm_num) ht).const_mul w)
  rw [show value3 f (S+T) (x+u) (y+v) (z+w) =
    value3 f (S+T) x y z + value3 f (S+T) u v w by unfold value3; ring, ← ei, ← ej]
  rw [average,average,← integral_add hi hj]
  refine (integral_mono_ae (hi.add hj) (integrable_const B) ?_).trans_eq (by simp)
  filter_upwards [Beta.support S T] with t hq
  exact sync_join hq (hd _ (show Measurable (scale f t) by unfold scale; fun_prop) C
    (fun _ => hc _)) (he _ (show Measurable (scale f (1-t)) by unfold scale; fun_prop) C
      (fun _ => hc _)) B h

def Anchor (d : ℕ) (z : ℝ) :=
  Block d (d+2) (-((d:ℝ)-2+z)/2) (d-2+z) (2-z/2)

theorem extend_anchor {d : ℕ} {z : ℝ} (hd : 4 ≤ d) (ha : Anchor d z)
    (ho : Block 10 10 (-5) 10 0) : Anchor (d+10) z := by
  have h : (4:ℝ) ≤ d := by exact_mod_cast hd
  have k := Block.join ha ho (by linarith) (by norm_num)
  unfold Anchor
  push_cast
  convert k using 1 <;> ring

theorem all_blocks (ho : Block 10 10 (-5) 10 0)
    (ha : ∀ d : ℕ, 4 ≤ d → d ≤ 13 → Anchor d 0 ∧ Anchor d (2/(d+1)))
    {d : ℕ} (hd : 4 ≤ d) : Anchor d (2/(d+1)) := by
  obtain ⟨a,r,h₁,h₂,eq⟩ := decompose d hd
  have h : (4:ℝ) ≤ a := by exact_mod_cast h₁
  have k : (a:ℝ) ≤ d := by exact_mod_cast (show a ≤ d by omega)
  have b : Anchor a (2/(d+1)) := by
    intro f hm C hc B hB
    have h₀ := (ha a h₁ h₂).1 f hm C hc B hB
    have h₃ := (ha a h₁ h₂).2 f hm C hc B hB
    unfold value3 at *
    obtain ⟨hp,he⟩ := interpolation h k (average f 1 (a+2-1))
      (average f 2 (a+2-2)) (average f 3 (a+2-3))
    unfold signedCount at he
    rw [he]
    linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left h₃ hp.1]
  have e : ∀ n : ℕ, Anchor (a+10*n) (2/(d+1)) := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact extend_anchor (by omega) ih ho
  exact (congrArg (fun n => Anchor n (2/(d+1))) eq).mpr (e r)

end SignedBlocks


theorem complex_target {d : ℕ} (hd : 4 ≤ d) (ha : Anchor d (2/(d+1)))
    {f : ℝ → ℝ} {C B b : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B) :
    target d 1 f ≤ 16/9*B + 3/2*b := by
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
  have h := ha g hg _ hg' (16/9*B+3/2*(b-d*f 0)) (by
    intro l k hl hk
    rw [cost,eq,eq]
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
  rw [show (d:ℝ)+2-1 = d+1 by ring, add_sub_cancel_right,
    show (d:ℝ)+2-3 = d-1 by ring,e 1 _ (by norm_num) (by linarith),
    e 2 _ (by norm_num) (by linarith),e 3 _ (by norm_num) (by linarith)] at h
  rw [target, ← complex_kernel hd' hm (fun t _ => hc t), signedCount]
  linarith

theorem complex_error {d : ℕ} (hd : 4 ≤ d) (ha : Anchor d (2/(d+1)))
    {f : ℝ → ℝ} {C B b : ℝ} (hm : Measurable f) (hc : ∀ t, |f t| ≤ C)
    (hs : ∀ x : List ℝ, x.length ≤ d → (∀ y ∈ x, 0 ≤ y) → x.sum = 1 →
      |(x.map f).sum + ((d:ℝ)-x.length)*f 0 - b| ≤ B) :
    |f 1 - d*((d:ℝ)+1)*(∫ t, t*f t ∂Beta.base d 1) +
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
  have h₁ := hs [1] (by simp;omega) (by simp) (by simp)
  simp at h₁
  unfold target at hp hn
  simp only [mul_neg,integral_neg] at hn
  have e := affine_integral (d := d) (by exact_mod_cast hd) zero_lt_one hm hc
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith
/-- A scalar orbit reduction: no selection of a measure-valued kernel is assumed. -/
theorem complex_quotient {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (W : Submodule ℝ E)
    (one : H) (S : E →ₗ[ℝ] H) {d : ℕ} (hd : 4 ≤ d)
    (ho : Block 10 10 (-5) 10 0)
    (ha' : ∀ n : ℕ, 4 ≤ n → n ≤ 13 → Anchor n 0 ∧ Anchor n (2/(n+1)))
    (ev : X → E →ₗ[ℝ] ℝ) (hn : ∀ f R, 0 ≤ R → (∀ x, |ev x f| ≤ R) → ‖f‖ ≤ R)
    (he : ∃ e ∈ W, ∀ x, ev x e = 1)
    (lat : E → X → ℝ → ℝ) (hm : ∀ f x, Measurable (lat f x))
    (hc : ∀ f x, ∃ C, ∀ t, |lat f x t| ≤ C)
    (ha : ∀ f x, lat f x 1 = ev x f)
    (ht : ∀ f, ∃ m ∈ W, ∀ x, ev x m = ∫ t, t*lat f x t ∂Beta.base d 1)
    (hc' : ∀ f, ∃ m ∈ W, ∀ x, ev x m = ∫ t, lat f x t ∂Beta.base d 1)
    (hs : ∀ f x (b : ℝ) (l : List ℝ), l.length ≤ d → (∀ y ∈ l, 0 ≤ y) → l.sum = 1 →
      |(l.map (lat f x)).sum + ((d:ℝ)-l.length)*lat f x 0 - b| ≤ ‖S f - b • one‖) :
    Split.quotient W one S ≤ 25/9 := by
  unfold Split.quotient
  apply Real.sSup_le _ (by norm_num)
  rintro r ⟨f,hf,rfl⟩
  rw [div_le_iff₀ hf,mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 25/9)]
  apply le_ciInf
  intro b
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 25/9),mul_comm]
  obtain ⟨e,he',he⟩ := he
  obtain ⟨m,hm',ht⟩ := ht f
  obtain ⟨c,hw,ec⟩ := hc' f
  let q : W := ⟨(d*((d:ℝ)+1)) • m - ((d:ℝ)/2) • c - (b/2) • e,
    W.sub_mem (W.sub_mem (W.smul_mem _ hm') (W.smul_mem _ hw)) (W.smul_mem _ he')⟩
  refine (ciInf_le (f := fun q : W => ‖f-q.val‖)
    ⟨0, by rintro _ ⟨i,rfl⟩; exact norm_nonneg _⟩ q).trans ?_
  apply hn _ _ (by positivity)
  intro x
  obtain ⟨C,h⟩ := hc f x
  have k := complex_error hd (all_blocks ho ha' hd) (hm f x) h (hs f x b)
  rw [ha] at k
  simp only [q,map_sub,map_smul,smul_eq_mul,he,ht,ec,mul_one]
  simpa only [sub_eq_add_neg,neg_add,neg_neg,add_assoc,add_comm,add_left_comm] using k

end ProjectiveMomentLifting.DimensionBounds
