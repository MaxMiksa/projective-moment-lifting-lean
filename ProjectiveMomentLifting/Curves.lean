import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace ProjectiveMomentLifting.Curves
open Set Real
open scoped Classical

/-! A filtered pair of algebraic curves and its countable propagation.
The variables are squared coordinates. The involutions act by swapping
coordinates and by replacing the second coordinate with T X Y. -/

def cubic (t : ℝ) := 2*t^3 + 2*t^2 - 4*t - 3

theorem root_exists : ∃ t : ℝ, t ∈ Icc 1 2 ∧ cubic t = 0 := by
  apply intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
    (show Continuous cubic by unfold cubic; fun_prop).continuousOn
  norm_num [cubic]

def rho : ℝ := root_exists.choose

def seeds : Set ℝ := {2, 2 + 2*√3, 5 + √33, 4*(1+rho)^2/(2+3*rho)}

def Z (x : ℝ) : Prop := ∃ n : ℕ, ∃ s ∈ seeds, x = 4^n*s

def B (x : ℝ) : ℝ := if Z x then 0 else if Z (1/x) then 2 else 1

def T (X Y : ℝ) := (1+X)^2/Y

def C (X Y : ℝ) : Prop := Y = 2+3*X ∨ (1+Y)^2 = 3*X*Y

def param (X Y : ℝ) := (√Y + √(3*X))^2/4

def active (x : ℝ) : Prop := B x + B (1/(4*x)) = 2

def C0 (X Y : ℝ) : Prop :=
  (Y = 2+3*X ∧ active (param X Y)) ∨ ((1+Y)^2 = 3*X*Y ∧ active Y)

def orbit (w z X Y : ℝ) : Prop :=
  (X = w ∧ Y = z) ∨
  ((X = (w+3*z+2*√(3*z*w))/4 ∨ X = (w+3*z-2*√(3*z*w))/4) ∧ Y = w+z-X)

def N (X Y : ℝ) : Prop := ∃ z V, Z z ∧ C z V ∧ orbit (T z V) z X Y

def P (X Y : ℝ) : Prop := C0 X Y ∨ N X Y

def G (X Y : ℝ) : ℝ := if P X Y then 1 else if P Y X then -1 else 0

/-- Only the discrete propagation needs separate collision tests.
The continuous conflicts are excluded below by real arithmetic. -/
structure Exclusions : Prop where
  swap : ∀ {X Y}, N X Y → ¬ (C Y X ∨ N Y X)
  chain : ∀ {X Y}, N X Y → ¬ Z X
  partner : ∀ {X Y}, N X Y → ¬ (C X (T X Y) ∨ N X (T X Y))

variable {x y X Y V : ℝ}

theorem rho_spec : rho ∈ Icc (1:ℝ) 2 ∧ cubic rho = 0 := root_exists.choose_spec

theorem rho_interval : 1 < rho ∧ rho < 2 := by
  obtain ⟨⟨hl,hu⟩,he⟩ := rho_spec
  constructor
  · exact lt_of_le_of_ne hl (by intro e; rw [← e] at he; norm_num [cubic] at he)
  · exact lt_of_le_of_ne hu (by intro e; rw [e] at he; norm_num [cubic] at he)

theorem eq_rho (hx : 0 < x) (h : cubic x = 0) : x = rho := by
  have hr := rho_spec.1.1
  have h1 : 1 < x := by
    by_contra! hle
    unfold cubic at h
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hle)]
  have h2 := rho_spec.2
  unfold cubic at h h2
  have h3 : (x-rho)*(2*x^2+2*x*rho+2*rho^2+2*x+2*rho-4) = 0 := by
    linear_combination h - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (by nlinarith))

private theorem sqrt3_bounds : 1 < √3 ∧ √3 < 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

private theorem sqrt33_bounds : 5 < √33 ∧ √33 < 6 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  constructor <;> nlinarith [Real.sqrt_nonneg 33]

private theorem last_bounds :
    3 < 4*(1+rho)^2/(2+3*rho) ∧ 4*(1+rho)^2/(2+3*rho) < 5 := by
  have hr := rho_spec.1.1
  have ht := rho_spec.1.2
  have hd : 0 < 2+3*rho := by linarith
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> nlinarith

/-- No comparison of algebraic numbers in a residue field is needed for
the initial points: the gap directly below the chains suffices. -/
theorem seed_bounds (hs : x ∈ seeds) : x = 2 ∨ 3 < x ∧ x < 8 ∨ 10 < x ∧ x < 11 := by
  simp only [seeds, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by constructor <;> linarith [sqrt3_bounds]))
  · exact Or.inr (Or.inr (by constructor <;> linarith [sqrt33_bounds]))
  · exact Or.inr (Or.inl (by constructor <;> linarith [last_bounds]))

theorem Z_gap (h : Z x) : x = 2 ∨ 3 < x := by
  rcases h with ⟨n,s,hs,rfl⟩
  have hgap : s = 2 ∨ 3 < s := by
    rcases seed_bounds hs with h|h|h
    · exact Or.inl h
    · exact Or.inr h.1
    · exact Or.inr (by linarith)
  cases n with
  | zero => simpa using hgap
  | succ n =>
    right
    rw [pow_succ]
    have hs2 : 2 ≤ s := by rcases hgap with h|h <;> linarith
    have hn : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
    nlinarith

theorem seed_no_predecessor (hs : 4*x ∈ seeds) : ¬ Z x := by
  intro hz
  rcases Z_gap hz with he|he <;> rcases seed_bounds hs with h|h|h <;> linarith

theorem Z_ge (h : Z x) : 2 ≤ x := by
  rcases Z_gap h with h|h <;> linarith

theorem seed_Z (h : x ∈ seeds) : Z x := ⟨0,x,h,by simp⟩

theorem Z_four (h : Z x) : Z (4*x) := by
  rcases h with ⟨n,s,hs,rfl⟩
  exact ⟨n+1,s,hs,by ring⟩

theorem chain_unique {s t : ℝ} {n m : ℕ} (hs : s ∈ seeds) (ht : t ∈ seeds)
    (he : (4:ℝ)^n*s = 4^m*t) : n = m ∧ s = t := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, by simpa using he⟩
    | succ m =>
      have h : 4*(4^m*t) ∈ seeds := by
        rw [show 4*(4^m*t) = s by rw [pow_zero,one_mul] at he; rw [he]; ring]
        exact hs
      exact (seed_no_predecessor h ⟨m,t,ht,rfl⟩).elim
  | succ n ih =>
    cases m with
    | zero =>
      have h : 4*(4^n*s) ∈ seeds := by
        rw [show 4*(4^n*s) = t by rw [pow_zero,one_mul] at he; rw [← he]; ring]
        exact ht
      exact (seed_no_predecessor h ⟨n,s,hs,rfl⟩).elim
    | succ m =>
      rw [pow_succ,pow_succ] at he
      have h : (4:ℝ)^n*s = 4^m*t := by linarith
      exact ⟨congrArg Nat.succ (ih h).1,(ih h).2⟩

theorem seeds_card : seeds.ncard = 4 := by
  have hs : 5 < 2 + 2*√3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt3_bounds.1]
  obtain ⟨h3,h4⟩ := last_bounds
  have h5 := sqrt33_bounds.1
  have h6 := sqrt3_bounds.2
  have hA : (2:ℝ) ∉ ({2+2*√3,5+√33,4*(1+rho)^2/(2+3*rho)} : Set ℝ) := by
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro (e|e|e) <;> linarith
  have hB : 2+2*√3 ∉ ({5+√33,4*(1+rho)^2/(2+3*rho)} : Set ℝ) := by
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro (e|e) <;> linarith
  have hC : 5+√33 ≠ 4*(1+rho)^2/(2+3*rho) := by linarith
  unfold seeds
  rw [Set.ncard_insert_of_not_mem hA, Set.ncard_insert_of_not_mem hB, Set.ncard_pair hC]

theorem Z_four_iff : Z (4*x) ↔ 4*x ∈ seeds ∨ Z x := by
  constructor
  · rintro ⟨n,s,hs,h⟩
    cases n with
    | zero => exact Or.inl (by rw [h,pow_zero,one_mul]; exact hs)
    | succ n =>
      rw [pow_succ] at h
      exact Or.inr ⟨n,s,hs,by linarith⟩
  · exact fun h => h.elim seed_Z Z_four

theorem Z_not_inv (h : Z x) : ¬ Z (1/x) := by
  intro h'
  have hx := Z_ge h
  have hi := (le_div_iff₀ (by linarith : 0 < x)).mp (Z_ge h')
  linarith

theorem B_range (x : ℝ) : B x = 0 ∨ B x = 1 ∨ B x = 2 := by
  unfold B
  split_ifs <;> simp

theorem B_zero (h : Z x) : B x = 0 := if_pos h

theorem B_two (h : Z (1/x)) : B x = 2 := by
  rw [B, if_neg (fun hz => Z_not_inv hz h), if_pos h]

theorem B_inv (x : ℝ) : B x + B (1/x) = 2 := by
  by_cases h : Z x
  · rw [B_zero h, B_two (by simpa using h : Z (1/(1/x)))]
    norm_num
  by_cases h' : Z (1/x)
  · rw [B_zero h', B_two h']
    norm_num
  rw [B, B, if_neg h, if_neg h', if_neg h', show 1/(1/x) = x by simp, if_neg h]
  norm_num

theorem B_half : B (1/2) = 2 := by
  apply B_two
  norm_num
  exact seed_Z (by simp [seeds])

theorem initial_B (hs : 4*x ∈ seeds) (hx : 1/2 < x) :
    B x = 1 ∧ B (1/(4*x)) = 2 := by
  have hn : ¬ Z (1/x) := by
    intro hz
    have hh := (le_div_iff₀ (by linarith : 0 < x)).mp (Z_ge hz)
    linarith
  exact ⟨by rw [B,if_neg (seed_no_predecessor hs),if_neg hn],
    B_two (by simpa using seed_Z hs)⟩

theorem B_pair (h : x*y = 1/4) : 2 ≤ B x + B y := by
  have aux : ∀ {u v : ℝ}, u*v = 1/4 → Z u → B v = 2 := by
    intro u v huv hu
    have hv : v ≠ 0 := by intro e; rw [e] at huv; norm_num at huv
    apply B_two
    rw [show 1/v = 4*u by rw [div_eq_iff hv]; linarith]
    exact Z_four hu
  by_cases hx : Z x
  · rw [B_zero hx, aux h hx]; norm_num
  by_cases hy : Z y
  · rw [B_zero hy, aux (mul_comm x y ▸ h) hy]; norm_num
  rw [B, B, if_neg hx, if_neg hy]
  split_ifs <;> norm_num

/-- On a quarter-product pair only the four initial points can force
strict inequality in the pair estimate. -/
theorem pair_sum_iff (hp : x*y = 1/4) :
    B x + B y = 2 ↔ 4*x ∉ seeds ∧ 4*y ∉ seeds := by
  have hx : x ≠ 0 := by intro e; rw [e] at hp; norm_num at hp
  have hy : y ≠ 0 := by intro e; rw [e] at hp; norm_num at hp
  have ex : 1/x = 4*y := by rw [div_eq_iff hx]; linarith
  have ey : 1/y = 4*x := by rw [div_eq_iff hy]; linarith
  constructor
  · have aux : ∀ {u v : ℝ}, 1/v = 4*u → B u + B v = 2 → 4*u ∉ seeds := by
      intro u v he hb hs
      have hv := B_two (show Z (1/v) by rw [he]; exact seed_Z hs)
      rw [hv,B,if_neg (seed_no_predecessor hs)] at hb
      split at hb <;> norm_num at hb
    intro h
    exact ⟨aux ey h,aux ex (by linarith)⟩
  · rintro ⟨hs,ht⟩
    by_cases h : Z x
    · rw [B_zero h,B_two (by rw [ey]; exact Z_four h : Z (1/y))]
      norm_num
    by_cases g : Z y
    · rw [B_zero g,B_two (by rw [ex]; exact Z_four g : Z (1/x))]
      norm_num
    have hn : ¬ Z (1/x) := by rw [ex,Z_four_iff]; exact not_or.mpr ⟨ht,g⟩
    have hm : ¬ Z (1/y) := by rw [ey,Z_four_iff]; exact not_or.mpr ⟨hs,h⟩
    rw [B,B,if_neg h,if_neg g,if_neg hn,if_neg hm]
    norm_num

theorem active_symm (h : x*y = 1/4) : active x ↔ active y := by
  have aux : ∀ {u v : ℝ}, u*v = 1/4 → 1/(4*u) = v := by
    intro u v huv
    have hu : u ≠ 0 := by intro e; rw [e] at huv; norm_num at huv
    rw [div_eq_iff (by positivity : (4:ℝ)*u ≠ 0)]
    linarith
  unfold active
  rw [aux h, aux (show y*x = 1/4 by linarith), add_comm]

private theorem inactive (hx : 1/2 < x) (hs : 4*x ∈ seeds) : ¬ active x := by
  obtain ⟨h1,h2⟩ := initial_B hs hx
  rw [active,h1,h2]
  norm_num

theorem inactive_second : ¬ active ((1+√3)/2) := by
  obtain ⟨hl,hu⟩ := sqrt3_bounds
  apply inactive (by linarith)
  simp only [seeds, mem_insert_iff, mem_singleton_iff]
  exact Or.inr (Or.inl (by ring))

theorem inactive_third (h : 4*y = 5 + √33) : ¬ active y := by
  obtain ⟨hl,hu⟩ := sqrt33_bounds
  apply inactive (by linarith)
  rw [h]
  simp [seeds]

theorem inactive_fourth : ¬ active ((1+rho)^2/(2+3*rho)) := by
  obtain ⟨hl,hu⟩ := last_bounds
  rw [mul_div_assoc] at hl hu
  apply inactive (by linarith)
  rw [← mul_div_assoc]
  simp [seeds]

theorem C0_C (h : C0 X Y) : C X Y := h.imp And.left And.left

private theorem swap_cross (hx : 0 < X) (ha : Y = 2+3*X)
    (hb : (1+X)^2 = 3*Y*X) : ¬ active (param X Y) ∧ ¬ active X := by
  have hy : 0 < Y := by linarith
  have he : 4*X+1 = √3 := by
    have hh : (4*X+1)^2 = 3 := by rw [ha] at hb; nlinarith
    rw [← hh, Real.sqrt_sq (by positivity)]
  have hc : √Y * √(3*X) = 1+X := by
    rw [← Real.sqrt_mul hy.le, show Y*(3*X) = (1+X)^2 by linarith,
        Real.sqrt_sq (by positivity)]
  have hp : param X Y = (1+√3)/2 := by
    unfold param
    nlinarith [Real.sq_sqrt hy.le, Real.sq_sqrt (by positivity : 0 ≤ 3*X)]
  have hm : X*((1+√3)/2) = 1/4 := by
    rw [← he]
    rw [ha] at hb
    nlinarith
  rw [hp, active_symm hm]
  exact ⟨inactive_second, inactive_second⟩

/-- A retained point cannot meet even the unfiltered opposite locus. -/
theorem C0_swap (hx : 0 < X) (hy : 0 < Y) (h : C0 X Y) : ¬ C Y X := by
  intro hs
  rcases h with ⟨ha,hp⟩|⟨hb,hp⟩ <;> rcases hs with hc|hd
  · linarith
  · exact (swap_cross hx ha hd).1 hp
  · exact (swap_cross hy hc hb).2 hp
  · have e : X = Y := by nlinarith
    subst X
    have gt : 1 < Y := by nlinarith
    have hh : (2*Y-1)^2 = 3 := by nlinarith
    have he : 2*Y-1 = √3 := by rw [← hh, Real.sqrt_sq (by linarith)]
    exact inactive_second (by rwa [show (1+√3)/2 = Y by linarith])

theorem T_mul (X : ℝ) (hy : Y ≠ 0) : Y*T X Y = (1+X)^2 := by
  unfold T
  field_simp

theorem T_pos (hx : 0 < X) (hy : 0 < Y) : 0 < T X Y := by
  unfold T
  positivity

theorem T_T (hx : 0 < X) (hy : 0 < Y) : T X (T X Y) = Y := by
  change (1+X)^2 / T X Y = Y
  exact (div_eq_iff (T_pos hx hy).ne').mpr (T_mul X hy.ne').symm

private theorem partner_cross (hx : 0 < X) (ha : Y = 2+3*X)
    (hb : (1+V)^2 = 3*X*V) (ht : Y*V = (1+X)^2) : ¬ active V := by
  subst Y
  have hf : (4*X+3)*cubic X = 0 := by
    unfold cubic
    linear_combination
      -(2+3*X)^2 * hb + ((2+3*X)*V + (1+X)^2 + (2-3*X)*(2+3*X)) * ht
  have he := eq_rho hx ((mul_eq_zero.mp hf).resolve_left (by positivity))
  subst X
  have hr : 0 < 2+3*rho := by positivity
  rw [show V = (1+rho)^2/(2+3*rho) by rw [eq_div_iff hr.ne']; linarith]
  exact inactive_fourth

/-- At a fixed abscissa, two retained ordinates cannot be partners. -/
theorem C0_partner_mul (hx : 0 < X) (_hy : 0 < Y) (hv : 0 < V)
    (ht : Y*V = (1+X)^2) (h : C0 X Y) : ¬ C0 X V := by
  intro hs
  rcases h with ⟨ha,hp⟩|⟨hb,hp⟩ <;> rcases hs with ⟨hc,hq⟩|⟨hd,hq⟩
  · rw [ha,hc] at ht
    nlinarith
  · exact partner_cross hx ha hd ht hq
  · exact partner_cross hx hc hb (by rw [mul_comm]; exact ht) hp
  · have hf : (Y-V)*(Y*V-1) = 0 := by linear_combination V*hb - Y*hd
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by nlinarith))
    subst V
    have e : Y = 1+X := by nlinarith
    rw [e] at hb
    have hq' : (4*Y-5)^2 = 33 := by rw [e]; nlinarith
    have hg : 0 ≤ 4*Y-5 := by nlinarith
    apply inactive_third _ hp
    rw [← hq', Real.sqrt_sq hg]
    ring

theorem C0_partner (hx : 0 < X) (hy : 0 < Y) (h : C0 X Y) : ¬ C0 X (T X Y) :=
  C0_partner_mul hx hy (T_pos hx hy) (T_mul X hy.ne') h

theorem countable_Z : {x | Z x}.Countable := by
  have hs : seeds.Finite := ((finite_singleton _).insert _).insert _ |>.insert _
  have h : (⋃ n : ℕ, (fun s : ℝ => 4^n*s) '' seeds).Countable :=
    countable_iUnion fun n => (hs.image _).countable
  apply h.mono
  rintro x ⟨n,s,hs',rfl⟩
  exact mem_iUnion.mpr ⟨n,s,hs',rfl⟩

theorem finite_C (z : ℝ) : {v | C z v}.Finite := by
  let r := √(3*z*(3*z-4))
  have hf : ({2+3*z,(3*z-2+r)/2,(3*z-2-r)/2} : Set ℝ).Finite := by simp
  apply hf.subset
  intro v hv
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases hv with h|h
  · exact Or.inl h
  right
  have e : (2*v+2-3*z)^2 = 3*z*(3*z-4) := by nlinarith
  have he : (2*v+2-3*z)^2 = r^2 := by
    unfold r
    rw [← e, Real.sq_sqrt (sq_nonneg _)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem finite_orbit (w z : ℝ) : {p : ℝ × ℝ | orbit w z p.1 p.2}.Finite := by
  let f := fun x : ℝ => (x,w+z-x)
  have hf : ({(w,z),f ((w+3*z+2*√(3*z*w))/4),
      f ((w+3*z-2*√(3*z*w))/4)} : Set (ℝ × ℝ)).Finite := by simp
  apply hf.subset
  rintro ⟨x,y⟩ h
  change orbit w z x y at h
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases h with ⟨rfl,rfl⟩|⟨h|h,rfl⟩
  · exact Or.inl rfl
  · subst x; exact Or.inr (Or.inl rfl)
  · subst x; exact Or.inr (Or.inr rfl)

theorem countable_N : {p : ℝ × ℝ | N p.1 p.2}.Countable := by
  have h : (⋃ z ∈ {x | Z x}, ⋃ v ∈ {v | C z v},
      {p : ℝ × ℝ | orbit (T z v) z p.1 p.2}).Countable :=
    countable_Z.biUnion fun z _ => (finite_C z).countable.biUnion fun v _ =>
      (finite_orbit _ _).countable
  apply h.mono
  rintro p ⟨z,v,hz,hv,ho⟩
  exact mem_iUnion₂.mpr ⟨z,hz,mem_iUnion₂.mpr ⟨v,hv,ho⟩⟩

theorem measurable_B : Measurable B := by
  have hi : Measurable (fun x : ℝ => 1/x) := measurable_const.div measurable_id
  exact Measurable.ite countable_Z.measurableSet measurable_const
    (Measurable.ite (countable_Z.measurableSet.preimage hi) measurable_const measurable_const)

theorem measurable_active : MeasurableSet {x | active x} := by
  have hi : Measurable (fun x : ℝ => 1/(4*x)) :=
    measurable_const.div (measurable_const.mul measurable_id)
  exact measurableSet_eq_fun (measurable_B.add (measurable_B.comp hi)) measurable_const

theorem measurable_C0 : MeasurableSet {p : ℝ × ℝ | C0 p.1 p.2} := by
  have ha : MeasurableSet {p : ℝ × ℝ | p.2 = 2+3*p.1} :=
    measurableSet_eq_fun measurable_snd (measurable_const.add (measurable_const.mul measurable_fst))
  have hb : MeasurableSet {p : ℝ × ℝ | (1+p.2)^2 = 3*p.1*p.2} :=
    measurableSet_eq_fun ((measurable_const.add measurable_snd).pow_const (2:ℕ))
      ((measurable_const.mul measurable_fst).mul measurable_snd)
  have hp : Continuous (fun p : ℝ × ℝ => param p.1 p.2) := by
    unfold param
    fun_prop
  exact (ha.inter (measurable_active.preimage hp.measurable)).union
    (hb.inter (measurable_active.preimage measurable_snd))

theorem measurable_P : MeasurableSet {p : ℝ × ℝ | P p.1 p.2} :=
  measurable_C0.union countable_N.measurableSet

theorem measurable_G : Measurable (fun p : ℝ × ℝ => G p.1 p.2) :=
  Measurable.ite measurable_P measurable_const
    (Measurable.ite (measurable_P.preimage (measurable_snd.prodMk measurable_fst))
      measurable_const measurable_const)

theorem P_subset (h : P X Y) : C X Y ∨ N X Y := h.imp_left C0_C

theorem P_swap (E : Exclusions) (hx : 0 < X) (hy : 0 < Y) (h : P X Y) :
    ¬ (C Y X ∨ N Y X) := by
  rcases h with h|h
  · rintro (hs|hs)
    · exact C0_swap hx hy h hs
    · exact E.swap hs (Or.inl (C0_C h))
  · exact E.swap h

theorem P_partner (E : Exclusions) (hx : 0 < X) (hy : 0 < Y) (h : P X Y) :
    ¬ P X (T X Y) := by
  intro ht
  rcases h with h|h
  · rcases ht with ht|ht
    · exact C0_partner hx hy h ht
    · apply E.partner ht
      rw [T_T hx hy]
      exact Or.inl (C0_C h)
  · exact E.partner h (P_subset ht)

theorem propagate (E : Exclusions) (h : P X Y) (hz : Z X) : N (T X Y) X := by
  rcases h with h|h
  · exact ⟨X,Y,hz,C0_C h,Or.inl ⟨rfl,rfl⟩⟩
  · exact (E.chain h hz).elim

theorem G_range (X Y : ℝ) : G X Y = 1 ∨ G X Y = -1 ∨ G X Y = 0 := by
  unfold G
  split_ifs <;> simp

theorem G_abs (X Y : ℝ) : |G X Y| ≤ 1 := by
  rcases G_range X Y with h|h|h <;> rw [h] <;> norm_num

theorem G_of_P (h : P X Y) : G X Y = 1 := if_pos h

theorem G_swap (E : Exclusions) (hx : 0 < X) (hy : 0 < Y) : G Y X = -G X Y := by
  have h : P X Y → ¬ P Y X := fun hp hq => P_swap E hx hy hp (P_subset hq)
  unfold G
  by_cases hp : P X Y
  · rw [if_neg (h hp), if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp]
    split <;> norm_num

theorem G_nonneg (E : Exclusions) (hx : 0 < X) (hy : 0 < Y) (hc : C X Y) :
    0 ≤ G X Y := by
  have hn : ¬ P Y X := fun hp => P_swap E hy hx hp (Or.inl hc)
  rw [G, if_neg hn]
  split <;> norm_num

theorem G_propagate (E : Exclusions) (hx : 0 < X) (hy : 0 < Y) (h : P X Y)
    (hz : Z X) : G X (T X Y) = -1 := by
  have hp : P (T X Y) X := Or.inr (propagate E h hz)
  rw [G, if_neg (P_partner E hx hy h), if_pos hp]

end ProjectiveMomentLifting.Curves
