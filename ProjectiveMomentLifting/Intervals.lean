import ProjectiveMomentLifting.Rates
import ProjectiveMomentLifting.DimensionBounds
import ProjectiveMomentLifting.OrbitLaw
import ProjectiveMomentLifting.TrineBounds

noncomputable section
namespace ProjectiveMomentLifting.Intervals
open MeasureTheory Quotient Finite DimensionBounds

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


variable {d : ℕ}

theorem real_fit (hd : 4 ≤ d) {f : Vec ℝ d → ℝ} (hf : BorelRay f)
    {r : ℝ} (hr : r ∈ Radii f) : 5/2*r ∈ Errors f := by
  obtain ⟨o⟩ := OrbitLaw.finite_orbit (by omega : 2 ≤ d) Dirichlet.real_shape f hf
  obtain ⟨b,hb⟩ := hr
  obtain ⟨C,hC⟩ := o.bounded_all
  refine ⟨affine o.A (d*((d:ℝ)/2+1)) (-b/2),hermitian_affine o.matrix _ _,?_⟩
  intro x hx
  have h := real_axis hd (o.measurable x hx) (hC x)
    (fun l hl hn hs => (o.list_average hx l hl hn hs).bound hb) ((o.axis x hx).bound hb)
  have hm := o.moment x hx
  push_cast at hm
  rw [eval_affine _ _ _ hx,← hm]
  convert h using 2
  ring

theorem bounded {K : Type*} [RCLike K] (h : 3/2 ≤ Cquot K d) :
    BddAbove (ratios K d) := by
  by_contra H
  rw [Cquot,Real.sSup_of_not_bddAbove H] at h
  norm_num at h

theorem real_interval (hd : 4 ≤ d) : 2 ≤ Cquot ℝ d ∧ Cquot ℝ d ≤ 5/2 := by
  have h := ratio_bounds (K := ℝ) (by omega : 3 ≤ d) (by norm_num : (0:ℝ) < 5/2)
    (fun _ hf _ hr => real_fit hd hf hr)
  exact ⟨le_csSup (bounded h.1) (Slopes.ratio_two ℝ (by omega)),h.2⟩

theorem complex_three : 13/6 ≤ Cquot ℂ 3 ∧ Cquot ℂ 3 ≤ 3 := by
  let p : Grouped.Plan := ⟨3,1,by decide⟩
  have h := OrbitLaw.grouped_quotient ℂ p Dirichlet.complex_shape
  refine ⟨le_csSup (bounded h.1) (TrineBounds.ratio_three ℂ), h.2.1.trans ?_⟩
  norm_num [p,Grouped.Plan.L,Grouped.Plan.z,Grouped.Plan.j,Grouped.Plan.r]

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

theorem complex_fit (hd : 4 ≤ d) (ha : Anchor d (2/(d+1))) {f : Vec ℂ d → ℝ} (hf : BorelRay f)
    {r : ℝ} (hr : r ∈ Radii f) : 25/9*r ∈ Errors f := by
  obtain ⟨o⟩ := OrbitLaw.finite_orbit (by omega : 2 ≤ d) Dirichlet.complex_shape f hf
  obtain ⟨b,hb⟩ := hr
  obtain ⟨C,hC⟩ := o.bounded_all
  refine ⟨affine o.A (d*((d:ℝ)+1)) (-(d:ℝ)/2*o.m-b/2),hermitian_affine o.matrix _ _,?_⟩
  intro x hx
  have h := complex_axis hd ha (o.measurable x hx) (hC x)
    (fun l hl hn hs => (o.list_average hx l hl hn hs).bound hb) ((o.axis x hx).bound hb)
  have hm := o.moment x hx
  have he := o.mean x hx
  simp only [Nat.cast_one,div_one] at hm he
  rw [eval_affine _ _ _ hx,← hm,← he]
  convert h using 2
  ring

theorem complex_interval (hd : 4 ≤ d) (ho : Block 10 10 (-5) 10 0)
    (ha : ∀ n : ℕ, 4 ≤ n → n ≤ 13 → Anchor n 0 ∧ Anchor n (2/(n+1))) :
    2 ≤ Cquot ℂ d ∧ Cquot ℂ d ≤ 25/9 := by
  have h := ratio_bounds (K := ℂ) (by omega : 3 ≤ d) (by norm_num : (0:ℝ) < 25/9)
    (fun _ hf _ hr => complex_fit hd (all_blocks ho ha hd) hf hr)
  exact ⟨le_csSup (bounded h.1) (Slopes.ratio_two ℂ (by omega)),h.2⟩

open Filter Asymptotics Rates

theorem asymptotic (K : Type*) [RCLike K] (n : ℕ) (hn : n = 2 ∨ n = 1)
    (hs : GammaRatio.shape K = 1/(n:ℝ))
    (hi : ∀ d N, admissible d N → Cquot K d ≤ 2 + slack d N + empirical N) :
    (fun d => Cquot K d - 2) =O[atTop] rate ∧ Tendsto (Cquot K) atTop (nhds 2) := by
  have lo : ∀ᶠ d in atTop, 2 ≤ Cquot K d := by
    filter_upwards [eventually_ge_atTop 4] with d hd
    let p : Grouped.Plan := ⟨d,n,by omega⟩
    have h := OrbitLaw.grouped_quotient K p hs
    exact le_csSup (bounded h.1) (Slopes.ratio_two K (by omega))
  exact ⟨compression_rate _ lo hi,compression_limit _ lo hi⟩

end ProjectiveMomentLifting.Intervals
