import ProjectiveMomentLifting.Curves

noncomputable section
namespace ProjectiveMomentLifting.Compensation
open Curves
open scoped Classical

variable {x y X Y V a b c : ℝ}

/-- The absolute value of a mixed hit. -/
def hit (x : ℝ) : ℝ := 3 - B x

theorem measurable_hit : Measurable hit := measurable_const.sub measurable_B

theorem hit_bounds (x : ℝ) : 1 ≤ hit x ∧ hit x ≤ 3 := by
  unfold hit
  rcases B_range x with h|h|h <;> rw [h] <;> norm_num

theorem pure_pair (x : ℝ) : 7 + -hit x + -hit (1/x) = 3 := by
  unfold hit
  linarith [B_inv x]

theorem three_hits : hit (1/2) + hit (1/2) + hit (1/2) = 3 := by
  norm_num [hit, B_half]

theorem opposite_hits (x y : ℝ) (hc : |c| ≤ 1) : |hit x + -hit y + c| ≤ 3 := by
  rw [abs_le] at hc ⊢
  constructor <;> linarith [hit_bounds x, hit_bounds y]

theorem no_hits (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a+b+c| ≤ 3 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem one_nonreal (x : ℝ) : |hit x + 0 + 0| ≤ 3 := by
  rw [abs_le]
  constructor <;> linarith [hit_bounds x]

private theorem upper_of_P (E : Exclusions) (hx : 0 < X) (hy : 0 < Y)
    (h : P X Y) : G X Y + G X (T X Y) ≤ B X := by
  rw [G_of_P h]
  by_cases hz : Z X
  · rw [G_propagate E hx hy h hz, B_zero hz]
    norm_num
  rw [G, if_neg (P_partner E hx hy h), B, if_neg hz]
  split_ifs <;> norm_num

theorem partner_upper (E : Exclusions) (hx : 0 < X) (hy : 0 < Y) :
    G X Y + G X (T X Y) ≤ B X := by
  by_cases h : P X Y
  · exact upper_of_P E hx hy h
  by_cases h' : P X (T X Y)
  · have hh := upper_of_P E hx (T_pos hx hy) h'
    rw [T_T hx hy, add_comm] at hh
    exact hh
  rw [G, G, if_neg h, if_neg h']
  have hb : 0 ≤ B X := by
    rcases B_range X with e|e|e <;> linarith
  split_ifs <;> linarith

theorem one_hit (E : Exclusions) (hx : 0 < X) (hy : 0 < Y) :
    |hit X + G X Y + G X (T X Y)| ≤ 3 := by
  rw [abs_le]
  constructor
  · linarith [(hit_bounds X).1, (abs_le.mp (G_abs X Y)).1, (abs_le.mp (G_abs X (T X Y))).1]
  · unfold hit
    linarith [partner_upper E hx hy]

theorem one_hit_mul (E : Exclusions) (hx : 0 < X) (hy : 0 < Y)
    (h : Y*V = (1+X)^2) : |hit X + G X Y + G X V| ≤ 3 := by
  rw [show V = T X Y by unfold T; rw [eq_div_iff hy.ne', mul_comm]; exact h]
  exact one_hit E hx hy

/-- The two chart descriptions of the negative hit parameters, unordered. -/
def PairChart (X Y x y : ℝ) : Prop :=
  (Y = 2+3*X ∧ x+y = (Y+3*X)/2) ∨ ((1+Y)^2 = 3*X*Y ∧ (x = Y ∨ y = Y))

theorem active_iff (h : x*y = 1/4) : active x ↔ B x + B y = 2 := by
  have hx : x ≠ 0 := by intro e; rw [e] at h; norm_num at h
  unfold active
  rw [show 1/(4*x) = y by rw [div_eq_iff (by positivity : (4:ℝ)*x ≠ 0)]; linarith]

theorem param_pair (hx : 0 ≤ X) (hy : 0 ≤ Y) (ha : Y = 2+3*X)
    (hp : x*y = 1/4) (hs : x+y = (Y+3*X)/2) : param X Y = x ∨ param X Y = y := by
  have hs' : param X Y = (Y+3*X+2*(√Y*√(3*X)))/4 := by
    unfold param
    nlinarith [Real.sq_sqrt hy, Real.sq_sqrt (by positivity : 0 ≤ 3*X)]
  have hr : (√Y*√(3*X))^2 = Y*(3*X) := by
    rw [mul_pow, Real.sq_sqrt hy, Real.sq_sqrt (by positivity)]
  have he : (param X Y-x)*(param X Y-y) = 0 := by
    rw [show (param X Y-x)*(param X Y-y) =
        param X Y ^ 2 - (x+y)*param X Y + x*y by ring, hs, hp, hs']
    linear_combination hr / 4 - (Y-3*X+2)*ha / 16
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

theorem PairChart.core (hx : 0 < X) (hy : 0 < Y) (hp : x*y = 1/4)
    (h : PairChart X Y x y) (he : B x + B y = 2) : C0 X Y := by
  have ax := (active_iff hp).mpr he
  have ay := (active_symm hp).mp ax
  rcases h with ⟨ha,hs⟩|⟨hb,hs⟩
  · refine Or.inl ⟨ha,?_⟩
    rcases param_pair hx.le hy.le ha hp hs with e|e
    · rwa [e]
    · rwa [e]
  · refine Or.inr ⟨hb,?_⟩
    rcases hs with rfl|rfl <;> assumption

theorem two_hits (E : Exclusions) (hx : 0 < X) (hy : 0 < Y)
    (hp : x*y = 1/4) (h : PairChart X Y x y) :
    |-hit x + -hit y + G X Y| ≤ 3 := by
  rw [abs_le]
  constructor
  · have hn := G_nonneg E hx hy (show C X Y from h.imp And.left And.left)
    unfold hit
    by_cases he : B x + B y = 2
    · rw [G_of_P (show P X Y from Or.inl (h.core hx hy hp he))]
      linarith
    have hpair := lt_of_le_of_ne (B_pair hp) (Ne.symm he)
    rcases B_range x with h1|h1|h1 <;> rcases B_range y with h2|h2|h2 <;> linarith
  · linarith [(hit_bounds x).1, (hit_bounds y).1, (abs_le.mp (G_abs X Y)).2]

/-- Scalar data of a basis, up to reordering and global sign. -/
inductive BasisCase : ℝ → ℝ → ℝ → Prop
  | poles (a : ℝ) : BasisCase a (-a) 0
  | pure (x : ℝ) : BasisCase 7 (-hit x) (-hit (1/x))
  | small {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
      BasisCase a b c
  | triple : BasisCase (hit (1/2)) (hit (1/2)) (hit (1/2))
  | mixed (x y : ℝ) {c : ℝ} (hc : |c| ≤ 1) : BasisCase (hit x) (-hit y) c
  | double {X Y x y : ℝ} (hx : 0 < X) (hy : 0 < Y) (hp : x*y = 1/4)
      (h : PairChart X Y x y) : BasisCase (-hit x) (-hit y) (G X Y)
  | complex (x : ℝ) : BasisCase (hit x) 0 0
  | single {X Y V : ℝ} (hx : 0 < X) (hy : 0 < Y) (h : Y*V = (1+X)^2) :
      BasisCase (hit X) (G X Y) (G X V)
  | neg {a b c : ℝ} : BasisCase a b c → BasisCase (-a) (-b) (-c)
  | swap {a b c : ℝ} : BasisCase a b c → BasisCase b a c
  | cycle {a b c : ℝ} : BasisCase a b c → BasisCase b c a

theorem basis_bound (E : Exclusions) (h : BasisCase a b c) : |a+b+c| ≤ 3 := by
  induction h with
  | poles a => simp
  | pure x => rw [pure_pair]; norm_num
  | small ha hb hc => exact no_hits ha hb hc
  | triple => rw [three_hits]; norm_num
  | mixed x y hc => exact opposite_hits x y hc
  | double hx hy hp h => exact two_hits E hx hy hp h
  | complex x => exact one_nonreal x
  | single hx hy h => exact one_hit_mul E hx hy h
  | neg _ ih => simpa only [← neg_add, abs_neg] using ih
  | swap _ ih => simpa only [add_comm,add_assoc,add_left_comm] using ih
  | cycle _ ih => simpa only [add_comm,add_assoc,add_left_comm] using ih

variable {w z : ℝ}

theorem vertical_pos (hz : Z z) (hc : C z V) : 0 < V := by
  have hz' := Z_ge hz
  rcases hc with e|e
  · linarith
  by_contra! hn
  have hv : V ≠ 0 := by intro h; rw [h] at e; norm_num at e
  nlinarith [mul_neg_of_pos_of_neg (show 0 < z by linarith) (lt_of_le_of_ne hn hv)]

/-- The first propagation step cannot produce a hit. -/
theorem partner_not_hit (hz : Z z) (hc : C z V) :
    T z V ≠ 3*z ∧ z ≠ 3*T z V := by
  have hz2 := Z_ge hz
  have hv := vertical_pos hz hc
  have ht := T_mul z hv.ne'
  constructor
  · intro e
    rw [e] at ht
    rcases hc with ha|hb
    · rw [ha] at ht
      nlinarith
    have he : V = z := by nlinarith
    rw [he] at ht
    nlinarith
  · intro e
    have hq : V*z = 3*(1+z)^2 := by
      linear_combination V*e + 3*ht
    rcases hc with ha|hb
    · rw [ha] at hq
      nlinarith
    have he : V = 2+3*z := by nlinarith
    rw [he] at hq
    nlinarith

theorem orbit_not_hit (hw : 0 < w) (hz : 0 < z) (hn : w ≠ 3*z) (hm : z ≠ 3*w)
    (ho : orbit w z X Y) : 0 < X ∧ 0 < Y ∧ X ≠ 3*Y ∧ Y ≠ 3*X := by
  rcases ho with ⟨rfl,rfl⟩|⟨ha,hb⟩
  · exact ⟨hw,hz,hn,hm⟩
  have he : (4*X-w-3*z)^2 = 12*z*w := by
    have hr : (Real.sqrt (3*z*w))^2 = 3*z*w := Real.sq_sqrt (by positivity)
    rcases ha with h|h <;> rw [h] <;> nlinarith
  have h1 : 0 < (w-3*z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  have h2 : 0 < (z-3*w)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm)
  have he' : (4*Y-3*w-z)^2 = 12*z*w := by
    rw [hb]; nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    nlinarith only [he,h1,mul_nonpos_of_nonpos_of_nonneg h
      (show 0 ≤ w+3*z by positivity),sq_nonneg X]
  · by_contra! h
    nlinarith only [he',h2,mul_nonpos_of_nonpos_of_nonneg h
      (show 0 ≤ 3*w+z by positivity),sq_nonneg Y]
  · intro h
    have e : 4*X-w-3*z = 2*w := by linarith
    rw [e] at he
    apply hn
    exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero hw.ne'
      (show w*(w-3*z) = 0 by nlinarith))
  · intro h
    have e : 4*X-w-3*z = -2*z := by linarith
    rw [e] at he
    apply hm
    exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero hz.ne'
      (show z*(z-3*w) = 0 by nlinarith))

theorem N_not_hit (hn : N X Y) : 0 < X ∧ 0 < Y ∧ X ≠ 3*Y ∧ Y ≠ 3*X := by
  obtain ⟨z,v,hz,hc,ho⟩ := hn
  have hp : 0 < z := by linarith [Z_ge hz]
  obtain ⟨h1,h2⟩ := partner_not_hit hz hc
  exact orbit_not_hit (T_pos hp (vertical_pos hz hc)) hp h1 h2 ho

/-- Without the propagated points the filtered curves alone do not
satisfy the one-hit inequality. -/
def curveOnly (X Y : ℝ) : ℝ := if C0 X Y then 1 else if C0 Y X then -1 else 0

private theorem active_large (hx : 3 < x) : active x := by
  have hp : x * (1/(4*x)) = 1/4 := by
    have hx' : 0 < x := by linarith
    field_simp
    ring
  rw [active_iff hp,pair_sum_iff hp]
  constructor
  · intro h
    rcases seed_bounds h with e|e|e <;> linarith
  · intro h
    have hl := Z_ge (seed_Z h)
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 4*x)] at hl
    linarith

theorem first_retained : C0 2 8 := by
  refine Or.inl ⟨by norm_num, active_large ?_⟩
  unfold param
  rw [add_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3*2)]
  refine lt_of_lt_of_le (b := (8+0+3*2)/4) (by norm_num) ?_
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add le_rfl (by positivity)) le_rfl) (by norm_num)

theorem propagation_required :
    hit 2 + curveOnly 2 8 + curveOnly 2 (T 2 8) = 4 := by
  have h₁ : ¬ C0 2 (T 2 8) := fun h => (by norm_num [C,T] : ¬ C 2 (T 2 8)) (C0_C h)
  have h₂ : ¬ C0 (T 2 8) 2 := fun h => (by norm_num [C,T] : ¬ C (T 2 8) 2) (C0_C h)
  have hz : Z 2 := seed_Z (by simp [seeds])
  rw [hit,B_zero hz,curveOnly,if_pos first_retained,curveOnly,if_neg h₁,if_neg h₂]
  norm_num

theorem propagation_sharp (E : Exclusions) :
    hit 2 + G 2 8 + G 2 (T 2 8) = 3 := by
  have hp : P 2 8 := Or.inl first_retained
  have hz : Z 2 := seed_Z (by simp [seeds])
  rw [hit,B_zero hz,G_of_P hp,G_propagate E (by norm_num) (by norm_num) hp hz]
  norm_num

end ProjectiveMomentLifting.Compensation
