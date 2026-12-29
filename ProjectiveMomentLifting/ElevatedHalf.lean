import ProjectiveMomentLifting.ElevatedCommon
import ProjectiveMomentLifting.RealSeeds

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

namespace Half

def value3 (f : ℝ → ℝ) (S x y z : ℝ) :=
  x*average f (1/2) (S-1/2)+y*average f (3/2) (S-3/2)+z*average f (5/2) (S-5/2)

def Block (P N : ℕ) (d : ℕ) (S x y z : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ), Measurable f → ∀ C, (∀ t, |f t| ≤ C) →
    Dominated P N d f (value3 f S x y z)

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

theorem Block.join {P N : ℕ} {d e : ℕ} {S T x y z u v w : ℝ}
    (hd : Block P N d S x y z) (he : Block P N e T u v w) (hs : 5/2 < S) (ht : 5/2 < T) :
    Block P N (d+e) (S+T) (x+u) (y+v) (z+w) := by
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


open RealSeeds (slot score_bound score_neg slot_elevates)
theorem rows_eq (d s : ℕ) (r : Rows) :
    checkRows 2 d s r = RealSeeds.checkRows d s r := by
  induction r with
  | nil => rfl
  | cons a r ih => cases a; simp [checkRows,RealSeeds.checkRows,ih]

theorem factor_eq (h t : ℕ) : factor 2 h t = RealSeeds.factor h t := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih => rw [factor,RealSeeds.factor,ih]

theorem raised_eq (h t : ℕ) (l : List ℕ) : raiseBy 2 h t l = RealSeeds.raiseBy h t l := by
  have aux (s : ℕ) (v : List ℕ) (i c : ℕ) :
      step 2 s v i c = RealSeeds.step s v i c := by
    induction v generalizing i c with
    | nil => rfl
    | cons w v ih => simp [step,RealSeeds.step,ih]
  induction h generalizing t l with
  | zero => rfl
  | succ h ih => rw [raiseBy,RealSeeds.raiseBy,ih,aux]

theorem sync_score {P N : ℕ} (hP : 0 < (P:ℝ)) (hN : 0 < (N:ℝ)) {d s : ℕ} {p n : Rows} {R : ℝ} (hR : 0 < R)
    (hp : RealSeeds.checkRows d s p = true) (hn : RealSeeds.checkRows d s n = true)
    (mp : (RealSeeds.mass p:ℝ) = (P:ℝ) * R) (mn : (RealSeeds.mass n:ℝ) = (N:ℝ) * R)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hc : ∀ t, |f t| ≤ C)
    {B : ℝ} (hb : ∀ l k, Allowed d l → Allowed d k → cost P N f l k ≤ B) :
    score (slot f s) p - score (slot f s) n ≤ 465817912560000000*R*B := by
  have hu : ∀ k, Allowed d k → (k.map (fun t => -f t)).sum ≤
      (465817912560000000*R*B - score (slot f s) p)/((N:ℝ)*R) := by
    intro k hk
    have h := score_bound hm hc hp (B := (465817912560000000*B + N*(k.map f).sum)/P) (by
      intro l hl
      have e := hb l k hl hk
      unfold cost at e
      rw [le_div_iff₀ hP]
      linarith)
    have e (l : List ℝ) : (l.map (fun t => -f t)).sum = -(l.map f).sum := by
      induction l with
      | nil => simp
      | cons t l ih => simp [ih,add_comm]
    rw [e,le_div_iff₀ (by positivity)]
    rw [mp, mul_comm (P:ℝ) R,mul_assoc,mul_div_cancel₀ _ hP.ne'] at h
    linarith
  have h := score_bound hm.neg (fun t => (abs_neg _).trans_le (hc t)) hn hu
  rw [score_neg,mn,mul_div_cancel₀ _ (by positivity : (N:ℝ)*R ≠ 0)] at h
  linarith


theorem of_certified {d t h x y z P N : ℕ} (ht : 6 ≤ t)
    (hP : 0 < P) (hN : 0 < N) (hv : Certified 2 d t h x y z P N) :
    Block P N d (t/2) (-(x:ℝ)/465817912560000000) (y/465817912560000000) (z/465817912560000000) := by
  obtain ⟨p,r,hv⟩ := hv
  intro f hm C hc B hb
  obtain ⟨hp,hr,mp,mr,he⟩ := identity hv (slot f (t+2*h))
  simp only [rows_eq,factor_eq,raised_eq, Nat.cast_mul] at hp hr mp mr he
  have hR : (0:ℝ) < RealSeeds.factor h t := by exact_mod_cast RealSeeds.factor_pos (by omega : 0 < t) h
  have h₁ := sync_score (by exact_mod_cast hP) (by exact_mod_cast hN) hR hp hr
    (by exact_mod_cast mp) (by exact_mod_cast mr) hm hc hb
  rw [RealSeeds.raise_dot (slot_elevates hm hc) _ _ _ (by simp; omega),
    RealSeeds.raise_dot (slot_elevates hm hc) _ _ _ (by simp; omega)] at he
  have e : dot (slot f t) 0 [0,y,z] - dot (slot f t) 0 [x,0,0] =
      465817912560000000 * value3 f (t/2) (-(x:ℝ)/465817912560000000) (y/465817912560000000) (z/465817912560000000) := by
    norm_num [dot,slot,DimensionBounds.shape,value3]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 465817912560000000*(RealSeeds.factor h t:ℝ) by positivity)
  linarith only [h₁,he,congrArg (fun a : ℝ => (RealSeeds.factor h t:ℝ)*a) e]

end Half

end ProjectiveMomentLifting.Elevated
