import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
open scoped InnerProductSpace
namespace ProjectiveMomentLifting.Orthant

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinates are axial and transverse. F is the degree-two evaluation.
Only a local quadratic comparison on the axis and two transverse directions
is used. The transverse quadratic term only needs radial homogeneity. -/
structure Fit (F : ℝ → E → ℝ) (u v : E) where
  A : ℝ
  L : E →ₗ[ℝ] ℝ
  B : E → ℝ
  radial : ∀ r : ℝ, ∀ y, B (r • y) = r^2 * B y
  bound : ∀ (x : ℝ) (y : E), (∃ r t : ℝ, y = r • u + t • v) →
    |F x y - (x^2 * A + x * L y + B y)| ≤ 4 * (x^2 + ‖y‖^2)

def Local (F : ℝ → E → ℝ) := ∀ u v, Nonempty (Fit F u v)

def cross (F : ℝ → E → ℝ) (y : E) : ℝ :=
  (F ‖y‖ y - F ‖y‖ (-y)) / (2 * ‖y‖)

variable {F : ℝ → E → ℝ}

omit [InnerProductSpace ℝ E] in
theorem cross_zero : cross F 0 = 0 := by simp [cross]

theorem Fit.cross_error {u v : E} (P : Fit F u v) (y : E)
    (hy : ∃ r t : ℝ, y = r • u + t • v) :
    |cross F y - P.L y| ≤ 8 * ‖y‖ := by
  by_cases h : y = 0
  · simp [h, cross_zero]
  have hn := norm_pos_iff.mpr h
  have hp := abs_le.mp (P.bound ‖y‖ y hy)
  have hm := P.bound ‖y‖ (-y) (by
    obtain ⟨r,t,ht⟩ := hy
    exact ⟨-r,-t, by rw [ht, neg_smul, neg_smul, neg_add]⟩)
  have he : P.B (-y) = P.B y := by simpa using P.radial (-1) y
  rw [norm_neg, map_neg, he] at hm
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  have h2 : 0 < 2 * ‖y‖ := by positivity
  unfold cross
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ h2, div_le_iff₀ h2]
  constructor <;> linarith

theorem merge (hf : Local F) (u v : E) :
    |cross F u + cross F v - cross F (u+v)| ≤ 16 * (‖u‖ + ‖v‖) := by
  obtain ⟨P⟩ := hf u v
  have hu := abs_le.mp (P.cross_error u ⟨1,0, by simp⟩)
  have hv := abs_le.mp (P.cross_error v ⟨0,1, by simp⟩)
  have hw := abs_le.mp (P.cross_error (u+v) ⟨1,1, by simp⟩)
  rw [map_add] at hw
  rw [abs_le]
  constructor <;> linarith [norm_add_le u v]

theorem sum_sq (h : ι → E) (s : Finset ι)
    (hh : ∀ i, ‖h i‖ = 1) (hp : ∀ i j, i ≠ j → ⟪h i, h j⟫_ℝ ≤ 0) :
    ‖∑ i ∈ s, h i‖ ^ 2 ≤ (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hx : ⟪h i, ∑ j ∈ s, h j⟫_ℝ ≤ 0 := by
      rw [inner_sum]
      exact sum_nonpos fun j hj => hp i j (by rintro rfl; contradiction)
    rw [sum_insert hi, card_insert_of_not_mem hi, norm_add_sq_real, hh]
    push_cast
    linarith

theorem balanced_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ 2*b) (h₂ : b ≤ 2*a) :
    4 * Real.sqrt (a+b) ≤ 3 * (Real.sqrt a + Real.sqrt b) := by
  have h := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have hs : 7 * (a+b) ≤ 18 * (Real.sqrt a * Real.sqrt b) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow (18:ℝ), mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [mul_nonneg ha hb]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg ha hb)]



/-- A balanced split gives a potential with a square-root saving at every node.
No padding or assumption about the number of leaves is required. -/
theorem tree (hf : Local F) (h : ι → E)
    (hh : ∀ i, ‖h i‖ = 1) (hp : ∀ i j, i ≠ j → ⟪h i, h j⟫_ℝ ≤ 0)
    (s : Finset ι) :
    |(∑ i ∈ s, cross F (h i)) - cross F (∑ i ∈ s, h i)| ≤
      64 * (s.card - Real.sqrt s.card) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.card = 0
    · simp [card_eq_zero.mp he, cross_zero]
    by_cases ho : s.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp ho
      simp
    obtain ⟨a,ha,hc⟩ := exists_subset_card_eq (Nat.div_le_self s.card 2)
    let b := s \ a
    have hb : b ⊆ s := sdiff_subset
    have hd : b.card = s.card - a.card := card_sdiff ha
    have ia := ih a (Finset.ssubset_iff_subset_ne.mpr ⟨ha, fun e => by
      have := congrArg Finset.card e
      omega⟩)
    have ib := ih b (Finset.ssubset_iff_subset_ne.mpr ⟨hb, fun e => by
      have := congrArg Finset.card e
      omega⟩)
    have hab : (a.card : ℝ) + b.card = s.card := by
      exact_mod_cast (show a.card + b.card = s.card by omega)
    have hs := balanced_sqrt (Nat.cast_nonneg a.card) (Nat.cast_nonneg b.card)
      (by exact_mod_cast (show a.card ≤ 2 * b.card by omega))
      (by exact_mod_cast (show b.card ≤ 2 * a.card by omega))
    rw [hab] at hs
    have norm_le (t : Finset ι) : ‖∑ i ∈ t, h i‖ ≤ Real.sqrt t.card :=
      Real.le_sqrt_of_sq_le (sum_sq h t hh hp)
    have hm := abs_le.mp (merge hf (∑ i ∈ b, h i) (∑ i ∈ a, h i))
    have hm' : (∑ i ∈ b, h i) + (∑ i ∈ a, h i) = ∑ i ∈ s, h i :=
      sum_sdiff ha
    rw [hm'] at hm
    have hx : (∑ i ∈ b, cross F (h i)) + (∑ i ∈ a, cross F (h i)) =
        ∑ i ∈ s, cross F (h i) := sum_sdiff ha
    rw [abs_le]
    constructor <;> linarith only [hx, abs_le.mp ia, abs_le.mp ib, hm,
      norm_le a, norm_le b, hs, hab]

/-- The transverse contraction and the axial coordinate are a and x.
The residual coefficient k equals a(1-a)bx. -/
def residual (F : ℝ → E → ℝ) (a b x : ℝ) (y : E) : ℝ :=
  F x ((a*b) • y) - a^2 * F x (b • y) - (1-a^2)*x^2 * F 1 0 -
    (a*(1-a)*b*x) * cross F y

theorem eliminate (hf : Local F) {a b x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hu : x^2 + b^2 = 1) {y : E} (hy : ‖y‖ = 1) :
    |residual F a b x y| ≤ 12 * (x^2 + (a*b)^2) := by
  obtain ⟨P⟩ := hf y y
  have h (t : ℝ) := P.bound x (t • y) ⟨t,0,by simp⟩
  simp only [P.radial, map_smul, smul_eq_mul, norm_smul, hy, mul_one,
    Real.norm_eq_abs, sq_abs] at h
  have he := h b
  rw [hu, mul_one] at he
  have hw := h (a*b)
  have hz := P.bound 1 0 ⟨0,0, by simp⟩
  have h0 : P.B 0 = 0 := by simpa using P.radial 0 y
  simp only [h0, map_zero, norm_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_zero, one_mul, add_zero, mul_one] at hz
  have hc := P.cross_error y ⟨1,0, by simp⟩
  rw [hy, mul_one] at hc
  have hr : 0 ≤ (1-a^2)*x^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  have hk : 0 ≤ a*(1-a)*b*x := by
    have : 0 ≤ 1-a := by linarith
    positivity
  have hk' : 2*(a*(1-a)*b*x) ≤ x^2 + (a*b)^2 := by
    nlinarith [sq_nonneg (x-a*b), show 0 ≤ a^2*b*x by positivity]
  have scale {r c : ℝ} (z : ℝ) (hz' : 0 ≤ z) (h' : |r| ≤ c) :
      -(z*c) ≤ z*r ∧ z*r ≤ z*c := by
    rw [← abs_le, abs_mul, abs_of_nonneg hz']
    exact mul_le_mul_of_nonneg_left h' hz'
  unfold residual
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hw, scale _ (sq_nonneg a) he, scale _ hr hz,
    scale _ hk hc, hk', congrArg (fun t => a^2*t) hu]



def q (a b x : ℝ) := x^2 + (a*b)^2

variable [Fintype ι]

/-- The two probability evaluations are kept separate from the tree. -/
def target (F : ℝ → E → ℝ) (h : ι → E) (a b x ξ : ℝ) : ℝ :=
  ((∑ i, F x ((a*b) • h i)) - ∑ i, F x (b • h i)) / Fintype.card ι +
    (1-q a b x)*ξ

def gap (F : ℝ → E → ℝ) (h : ι → E) (b x ξ : ℝ) : ℝ :=
  F 1 0 + (Fintype.card ι - 1 : ℝ)*ξ - ∑ i, F x (b • h i)

theorem weights {a b x d : ℝ} (hu : x^2 + b^2 = 1) (hd : d*x^2 = 1) :
    d*(1-q a b x) = (1-a^2)*(d-1) := by
  unfold q
  linarith only [hd, congrArg (fun t => d*a^2*t) hu, congrArg (fun t => a^2*t) hd]

theorem decompose (F : ℝ → E → ℝ) (h : ι → E) (a b x ξ : ℝ)
    (hu : x^2 + b^2 = 1) (hd : (Fintype.card ι : ℝ)*x^2 = 1) :
    Fintype.card ι * target F h a b x ξ =
      (∑ i, residual F a b x (h i)) + a*(1-a)*b*x * (∑ i, cross F (h i)) +
        (1-a^2)*gap F h b x ξ := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by intro e; rw [e,zero_mul] at hd; norm_num at hd
  unfold target gap residual
  rw [mul_add, mul_div_cancel₀ _ hn, ← mul_assoc _ (1-q a b x), weights hu hd]
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  linarith only [congrArg (fun z => (1-a^2)*z*F 1 0) hd]



theorem total_bound (v : ι → ℝ) (c : ℝ) (hv : ∀ i, |v i| ≤ c) :
    |∑ i, v i| ≤ Fintype.card ι * c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := univ) (fun i _ => hv i))

theorem cost (hf : Local F) (h : ι → E) (hh : ∀ i, ‖h i‖ = 1)
    (hp : ∀ i j, i ≠ j → ⟪h i, h j⟫_ℝ ≤ 0) (hs : ∑ i, h i = 0)
    {a b x ξ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hu : x^2 + b^2 = 1) (hd : (Fintype.card ι : ℝ)*x^2 = 1)
    (hg : |gap F h b x ξ| ≤ 2) :
    |target F h a b x ξ| ≤ 46 * q a b x := by
  have hn : 0 < (Fintype.card ι : ℝ) := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg x)]
  have hr := total_bound (fun i => residual F a b x (h i)) (12 * q a b x)
    (fun i => eliminate hf ha ha' hb hx hu (hh i))
  have ht := tree hf h hh hp univ
  rw [hs, cross_zero, sub_zero, card_univ] at ht
  have hk : 0 ≤ a*(1-a)*b*x := by
    have : 0 ≤ 1-a := by linarith
    positivity
  have hk' : 2*(a*(1-a)*b*x) ≤ q a b x := by
    unfold q
    nlinarith [sq_nonneg (x-a*b), show 0 ≤ a^2*b*x by positivity]
  have hw : 1-a^2 ≤ Fintype.card ι * q a b x := by
    unfold q
    nlinarith [mul_nonneg hn.le (sq_nonneg (a*b))]
  apply le_of_mul_le_mul_left _ hn
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, decompose F h a b x ξ hu hd]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hc := mul_le_mul_of_nonneg_left
    (ht.trans (show 64 * ((Fintype.card ι : ℝ) - Real.sqrt (Fintype.card ι)) ≤
      64 * Fintype.card ι by linarith [Real.sqrt_nonneg (Fintype.card ι)])) hk
  have h0 : 0 ≤ 1-a^2 := by nlinarith
  rw [abs_mul (a*(1-a)*b*x), abs_of_nonneg hk, abs_mul (1-a^2), abs_of_nonneg h0]
  linarith only [hr,hc,mul_le_mul_of_nonneg_left hk' hn.le,hw,
    mul_le_mul_of_nonneg_left hg h0]

/-- Complementary rows are represented at squared length q, not normalized.
The common two-dimensional rotation gives the first basis difference. -/
def first (F : ℝ → E → ℝ) (h : ι → E) (a b x : ℝ) : ℝ :=
  (∑ i, (F x ((a*b) • h i) + F (a*b) ((-x) • h i) -
    q a b x * (F x (b • h i) + F b ((-x) • h i)))) / Fintype.card ι

def remainder (F : ℝ → E → ℝ) (h : ι → E) (a b x ξ : ℝ) : ℝ :=
  (∑ i, (q a b x * F b ((-x) • h i) - F (a*b) ((-x) • h i))) / Fintype.card ι +
    (1-q a b x) * (ξ - (∑ i, F x (b • h i)) / Fintype.card ι)

theorem recoil (F : ℝ → E → ℝ) (h : ι → E) (a b x ξ : ℝ) :
    target F h a b x ξ - first F h a b x = remainder F h a b x ξ := by
  simp only [target, first, remainder, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring


/-- The same completion of a two-plane works for every angle. Its contribution
and the midpoint of the full basis sums are absorbed in one constant. -/
def PlaneTest (F : ℝ → E → ℝ) : Prop :=
  ∀ y, ‖y‖ = 1 → ∃ c : ℝ, ∀ r t : ℝ,
    |F r (t • y) + F t ((-r) • y) - (r^2+t^2)*c| ≤ r^2+t^2

theorem first_cost (hf : PlaneTest F) (h : ι → E) (hh : ∀ i, ‖h i‖ = 1)
    (a b x : ℝ) (hu : x^2 + b^2 = 1) :
    |first F h a b x| ≤ 2*q a b x := by
  have hq : 0 ≤ q a b x := by unfold q; positivity
  unfold first
  rw [abs_div, Nat.abs_cast]
  by_cases hd : (Fintype.card ι : ℝ) = 0
  · rw [hd, div_zero]
    positivity
  rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd)), mul_comm (2*q a b x)]
  apply total_bound
  intro i
  obtain ⟨c,hc⟩ := hf _ (hh i)
  have he := hc x b
  rw [hu, one_mul] at he
  have hw := hc x (a*b)
  change |_ - q a b x * c| ≤ q a b x at hw
  obtain ⟨hl,hr⟩ := abs_le.mp he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hw, mul_le_mul_of_nonneg_left hl hq,
    mul_le_mul_of_nonneg_left hr hq]

theorem recoil_cost (hf : Local F) (ht : PlaneTest F) (h : ι → E)
    (hh : ∀ i, ‖h i‖ = 1) (hp : ∀ i j, i ≠ j → ⟪h i, h j⟫_ℝ ≤ 0)
    (hs : ∑ i, h i = 0) {a b x ξ : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hu : x^2 + b^2 = 1) (hd : (Fintype.card ι : ℝ)*x^2 = 1)
    (hg : |gap F h b x ξ| ≤ 2) :
    |remainder F h a b x ξ| ≤ 48*q a b x := by
  rw [← recoil]
  refine (abs_sub _ _).trans ?_
  linarith only [cost hf h hh hp hs ha ha' hb hx hu hd hg, first_cost ht h hh a b x hu]

/-- Exact cancellation against quadratic tests, with independent axial,
mixed and transverse coefficients. -/
def quad (A : ℝ) (L : E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : ℝ) (y : E) :=
  x^2*A + x*L y + B y y

theorem cross_quad (A : ℝ) (L : E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (y : E) :
    cross (quad A L B) y = L y := by
  by_cases h : y = 0
  · simp [h, cross_zero]
  have hn := norm_pos_iff.mpr h
  rw [cross, div_eq_iff (by positivity : 2 * ‖y‖ ≠ 0)]
  simp [quad]
  ring

theorem residual_quad (A : ℝ) (L : E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (a b x : ℝ) (y : E) : residual (quad A L B) a b x y = 0 := by
  rw [residual, cross_quad]
  simp [quad]
  ring

theorem first_quad (A : ℝ) (L : E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (h : ι → E) (a b x : ℝ) (hu : x^2 + b^2 = 1) :
    first (quad A L B) h a b x = 0 := by
  have rot (y : E) (r t : ℝ) :
      quad A L B r (t • y) + quad A L B t ((-r) • y) =
      (r^2+t^2)*(A + B y y) := by
    simp [quad]
    ring
  simp only [first, rot, hu, q, one_mul, sub_self, sum_const_zero, zero_div]

theorem moments (A : ℝ) (L : E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (h : ι → E) (hs : ∑ i, h i = 0) (a b x ξ : ℝ)
    (hu : x^2 + b^2 = 1) (hd : (Fintype.card ι : ℝ)*x^2 = 1)
    (hg : gap (quad A L B) h b x ξ = 0) :
    target (quad A L B) h a b x ξ = 0 ∧ remainder (quad A L B) h a b x ξ = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by intro e; rw [e,zero_mul] at hd; norm_num at hd
  have he := decompose (quad A L B) h a b x ξ hu hd
  simp only [residual_quad, sum_const_zero, cross_quad, ← map_sum, hs, map_zero, hg,
    mul_zero, add_zero] at he
  have ht := (mul_eq_zero.mp he).resolve_left hn
  exact ⟨ht, by rw [← recoil, ht, first_quad A L B h a b x hu, sub_zero]⟩

end ProjectiveMomentLifting.Orthant
