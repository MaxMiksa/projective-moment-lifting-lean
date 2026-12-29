import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ProjectiveMomentLifting.Grouped

/-- The field parameter is the number of extra Gamma coordinates. -/
structure Plan where
  d : ℕ
  n : ℕ
  valid : (n = 2 ∧ 4 ≤ d) ∨ (n = 1 ∧ 3 ≤ d)

namespace Plan
variable (p : Plan)
def r : ℕ := (p.d + p.n) % (p.n + 1)
def j : ℕ := (p.d + p.n) / (p.n + 1)
def z : ℕ := p.d - p.j - p.r
def a : ℝ := 1 / p.n
def L : ℝ := (p.d - 1 : ℝ) / p.z

theorem slots : p.z + p.j + p.r = p.d ∧ 0 < p.z ∧
    (p.n + 1) * p.z = p.n * (p.d - 1 - p.r) ∧ p.r + 1 < p.d := by
  unfold z j r
  rcases p.valid with ⟨hn,h⟩ | ⟨hn,h⟩ <;> rw [hn] <;> omega

theorem dimension : (3 : ℝ) ≤ p.d := by
  exact_mod_cast (show 3 ≤ p.d by have := p.valid; omega)

theorem equator : p.L * p.z = (p.d : ℝ) - 1 := by
  have h : (0:ℝ) < p.z := by exact_mod_cast p.slots.2.1
  exact div_mul_cancel₀ _ h.ne'

theorem scale : p.L * (p.d - 1 - p.r : ℝ) = (1 + p.a) * (p.d - 1 : ℝ) := by
  obtain ⟨_,hz,he,hr⟩ := p.slots
  have hn : p.n ≠ 0 := by have := p.valid; omega
  have hh := congrArg Nat.cast (α := ℕ) (β := ℝ) he
  push_cast [Nat.cast_sub (show p.r ≤ p.d - 1 by omega), Nat.cast_sub (show 1 ≤ p.d by omega)] at hh
  unfold a L
  field_simp
  linear_combination -(p.d - 1 : ℝ) * hh

theorem coefficients :
    p.L - 1 - p.L * (p.r / (p.d - 1 : ℝ)) = p.a ∧
    p.L * (p.j - p.r / (p.d - 1 : ℝ)) = p.d * p.a + 1 := by
  have hd := p.dimension
  have h : (p.d : ℝ) - 1 ≠ 0 := by linarith
  have hc : p.L - 1 - p.L * (p.r / (p.d - 1 : ℝ)) = p.a := by
    field_simp
    linarith [p.scale]
  have hj : (p.z : ℝ) + p.j + p.r = p.d := by exact_mod_cast p.slots.1
  refine ⟨hc, ?_⟩
  linear_combination hc + p.scale + p.L * hj - p.equator

theorem bounds : 1 ≤ p.L ∧ 1 + p.L ≤ 4 ∧
    (p.n = 2 → 2*p.L ≤ 5 ∧ p.d*(2*p.L) + 1 ≤ 3*(p.d:ℝ) + 13) ∧
    (p.n = 1 → 2*p.L ≤ 6 ∧ p.d*(2*p.L) + 1 ≤ 4*(p.d:ℝ) + 9) := by
  have hz : (0:ℝ) < p.z := by exact_mod_cast p.slots.2.1
  have hd := p.dimension
  have he := p.equator
  have hl : 1 ≤ p.L := by
    have h : p.z + 1 ≤ p.d := by
      have hs := p.slots.1
      have hj : 2 ≤ p.j := by
        unfold j
        rcases p.valid with ⟨hn,h⟩ | ⟨hn,h⟩ <;> rw [hn] <;> omega
      omega
    have h' : (p.z : ℝ) + 1 ≤ p.d := by exact_mod_cast h
    exact le_of_mul_le_mul_right (by linarith) hz
  have hs := p.scale
  unfold a at hs
  refine ⟨hl, ?_⟩
  rcases p.valid with ⟨hn,h⟩ | ⟨hn,h⟩
  · have hle : 2*p.L ≤ 5 := by
      have hnat : 2*(p.d-1) ≤ 5*p.z := by unfold z j r; rw [hn]; omega
      have hreal : 2*((p.d:ℝ)-1) ≤ 5*p.z := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ p.d by omega)]
        exact_mod_cast hnat
      exact le_of_mul_le_mul_right (by linarith) hz
    have hr : (p.r:ℝ) ≤ 2 := by exact_mod_cast (show p.r ≤ 2 by unfold r; rw [hn]; omega)
    rw [hn] at hs
    norm_num at hs
    refine ⟨by linarith, fun _ => ⟨hle, ?_⟩, fun hh => by omega⟩
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ p.L by linarith)]
  · have hle : 2*p.L ≤ 6 := by
      have hnat : p.d-1 ≤ 3*p.z := by unfold z j r; rw [hn]; omega
      have hreal : (p.d:ℝ)-1 ≤ 3*p.z := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ p.d by omega)]
        exact_mod_cast hnat
      exact le_of_mul_le_mul_right (by linarith) hz
    have hr : (p.r:ℝ) ≤ 1 := by exact_mod_cast (show p.r ≤ 1 by unfold r; rw [hn]; omega)
    rw [hn] at hs
    norm_num at hs
    refine ⟨by linarith, fun hh => by omega, fun _ => ⟨hle, ?_⟩⟩
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ p.L by linarith)]

theorem cofinal (m : ℕ) (hd : p.d = 6*m + 1) : p.r = 0 ∧ p.L = 1 + p.a := by
  have hr : p.r = 0 := by
    unfold r
    rcases p.valid with ⟨hn,h⟩ | ⟨hn,h⟩ <;> rw [hn, hd] <;> omega
  have hs := p.coefficients.1
  rw [hr] at hs
  simp at hs
  exact ⟨hr, by linarith⟩

end Plan
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A contractive averaging operator, preserving the specified unit. -/
structure Law (u : G) (e : F) where
  op : G →L[ℝ] F
  unit : op u = e
  bound : ∀ g, ‖op g‖ ≤ ‖g‖

/-- The correction is split before taking norms. Only its second summand
takes values in the moment space. -/
structure Split (Q : Submodule ℝ F) (u : G) (S : F →ₗ[ℝ] G) (U V : ℝ) where
  main : G →L[ℝ] F
  common : G →L[ℝ] F
  small : ∀ g, ‖main g‖ ≤ U * ‖g‖
  total : ∀ g, ‖main g + common g‖ ≤ V * ‖g‖
  mass : main u + common u = 0
  shared : ∀ g, common g ∈ Q
  residual : ∀ f, f - (main (S f) + common (S f)) ∈ Q

def annihilator (Q : Submodule ℝ F) : Submodule ℝ (F →L[ℝ] ℝ) where
  carrier := {σ | ∀ q ∈ Q, σ q = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro σ τ hs ht q hq
    simp [hs q hq, ht q hq]
  smul_mem' := by
    intro c σ hs q hq
    simp [hs q hq]

namespace Split
variable {Q : Submodule ℝ F} {u : G} {S : F →ₗ[ℝ] G} {U V : ℝ}
    (k : Split Q u S U V)

/-- A single linear selection, not a family of extensions. -/
def lift : annihilator Q →ₗ[ℝ] (G →L[ℝ] ℝ) where
  toFun σ := σ.val.comp k.main
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem zero_mass (σ : annihilator Q) : k.lift σ u = 0 := by
  change σ.val (k.main u) = 0
  rw [eq_neg_of_add_eq_zero_left k.mass, map_neg, σ.property _ (k.shared u), neg_zero]

theorem right_inverse (σ : annihilator Q) (f : F) : k.lift σ (S f) = σ.val f := by
  have h := σ.property _ (k.residual f)
  rw [map_sub, map_add, σ.property _ (k.shared _), add_zero] at h
  exact (sub_eq_zero.mp h).symm

theorem lift_bound (hu : 0 ≤ U) (σ : annihilator Q) : ‖k.lift σ‖ ≤ U * ‖σ.val‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  exact (σ.val.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left (k.small g)
    (norm_nonneg _)).trans_eq (by ring)

def projection (f : F) : F := f - (k.main (S f) + k.common (S f))

theorem pointwise (f : F) (b : ℝ) :
    ‖f - k.projection f‖ ≤ V * ‖S f - b • u‖ := by
  have h := k.total (S f - b • u)
  rw [map_sub, map_sub, map_smul, map_smul, eq_neg_of_add_eq_zero_left k.mass] at h
  unfold projection
  convert h using 2
  module

include k in
theorem fit (f : F) (b : ℝ) : ∃ q ∈ Q, ‖f - q‖ ≤ U * ‖S f - b • u‖ := by
  refine ⟨f - k.main (S f - b • u), ?_, by simpa using k.small (S f - b • u)⟩
  have h := Q.add_mem (k.residual f) (k.shared (S f - b • u))
  rw [map_sub, map_smul] at h
  rw [map_sub, map_smul, eq_neg_of_add_eq_zero_left k.mass]
  convert h using 1
  module

/-- Distance in the uniform norm and half the oscillation, expressed by
best constant approximation on the basis side. -/
def distance (Q : Submodule ℝ F) (f : F) := ⨅ q : Q, ‖f - q.val‖
def defect (u : G) (g : G) := ⨅ b : ℝ, ‖g - b • u‖
def quotient (Q : Submodule ℝ F) (u : G) (S : F →ₗ[ℝ] G) :=
  sSup {r : ℝ | ∃ f, 0 < defect u (S f) ∧ r = distance Q f / defect u (S f)}

include k in
theorem uniform (hu : 0 < U) (f : F) :
    distance Q f ≤ U * defect u (S f) := by
  rw [mul_comm, ← div_le_iff₀ hu]
  apply le_ciInf
  intro b
  obtain ⟨q,hq,h⟩ := k.fit f b
  rw [div_le_iff₀ hu, mul_comm]
  exact le_trans (ciInf_le (f := fun q : Q => ‖f - q.val‖) ⟨0, by rintro _ ⟨i,rfl⟩; exact norm_nonneg _⟩ (⟨q,hq⟩ : Q)) h

include k in
theorem quotient_bound (hu : 0 < U) : quotient Q u S ≤ U := by
  unfold quotient
  apply Real.sSup_le _ hu.le
  rintro r ⟨f,hf,rfl⟩
  exact (div_le_iff₀ hf).mpr (k.uniform hu f)

include k in
theorem equal_moment (hu : 0 ≤ U) (μ ν : F →L[ℝ] ℝ)
    (hμ : ‖μ‖ ≤ 1) (hν : ‖ν‖ ≤ 1) (he : ∀ q ∈ Q, μ q = ν q) :
    ∃ lam : G →L[ℝ] ℝ, lam u = 0 ∧ (∀ f, lam (S f) = μ f - ν f) ∧ ‖lam‖ ≤ 2*U := by
  let σ : annihilator Q := ⟨μ - ν, fun q hq => sub_eq_zero.mpr (he q hq)⟩
  refine ⟨k.lift σ, k.zero_mass σ, k.right_inverse σ, (k.lift_bound hu σ).trans ?_⟩
  change U * ‖μ - ν‖ ≤ _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le μ ν).trans (by linarith)) hu

end Split

variable {Q : Submodule ℝ F} {u : G} {e : F} {S : F →ₗ[ℝ] G}

/-- Marginal data before cancellation. The two tilted Beta laws act
on a test by its first weighted moment and its complementary moment.
No joint independence of the columns is required. -/
structure Marginals (p : Plan) (Q : Submodule ℝ F) (u : G) (e : F) (S : F →ₗ[ℝ] G) where
  A : Law u e
  B : Law u e
  H : Law u e
  equatorial : F → F
  mean : F → F
  weighted : F → F
  fixed : ∀ f, A.op (S f) = f + ((p.d:ℝ) - 1) • equatorial f
  haar : ∀ f, H.op (S f) = (p.d:ℝ) • mean f
  grouped : ∀ f, B.op (S f) = (p.z:ℝ) • equatorial f +
    (p.d:ℝ) • ((p.j:ℝ) • weighted f + ((p.r:ℝ) / (p.d-1:ℝ)) • (mean f - weighted f))
  common : ∀ g, H.op g ∈ Q
  constants : ∀ f, mean f ∈ Q
  second : ∀ f, weighted f ∈ Q

namespace Marginals
variable {p : Plan} (m : Marginals p Q u e S)

def haarProjection (f : F) :=
  (p.d:ℝ) • (((p.d:ℝ) * p.a + 1) • m.weighted f - p.a • m.mean f)

theorem cancellation (f : F) :
    m.A.op (S f) - p.L • m.B.op (S f) + (p.L-1) • m.H.op (S f) =
      f - m.haarProjection f := by
  rw [m.fixed, m.grouped, m.haar]
  unfold haarProjection
  rw [← p.coefficients.2, ← p.coefficients.1, ← p.equator]
  module

theorem main_bound (g : G) :
    ‖m.A.op g - p.L • m.B.op g‖ ≤ (1 + p.L)*‖g‖ := by
  have hl : 0 ≤ p.L := le_trans zero_le_one p.bounds.1
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl, add_mul, one_mul]
  exact add_le_add (m.A.bound _) (mul_le_mul_of_nonneg_left (m.B.bound _) hl)

def split : Split Q u S (1 + p.L) (2*p.L) where
  main := m.A.op - p.L • m.B.op
  common := (p.L - 1) • m.H.op
  small := m.main_bound
  total g := by
    change ‖m.A.op g - p.L • m.B.op g + (p.L-1) • m.H.op g‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have hl : 0 ≤ p.L - 1 := sub_nonneg.mpr p.bounds.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    linarith [m.main_bound g, mul_le_mul_of_nonneg_left (m.H.bound g) hl]
  mass := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      m.A.unit, m.B.unit, m.H.unit]
    module
  shared g := Q.smul_mem _ (m.common g)
  residual f := by
    change f - (m.A.op (S f) - p.L • m.B.op (S f) + (p.L-1) • m.H.op (S f)) ∈ Q
    rw [m.cancellation, sub_sub_cancel]
    exact Q.smul_mem _ (Q.sub_mem (Q.smul_mem _ (m.second _)) (Q.smul_mem _ (m.constants _)))

include m in
theorem quotient_four : Split.quotient Q u S ≤ 4 :=
  (m.split.quotient_bound (by linarith [p.bounds.1])).trans p.bounds.2.1

include m in
theorem linear_selection :
    ∃ R : annihilator Q →ₗ[ℝ] (G →L[ℝ] ℝ), ∀ σ, R σ u = 0 ∧
      (∀ f, R σ (S f) = σ.val f) ∧ ‖R σ‖ ≤ (1 + p.L)*‖σ.val‖ := by
  exact ⟨m.split.lift, fun σ => ⟨m.split.zero_mass σ, m.split.right_inverse σ,
    m.split.lift_bound (by linarith [p.bounds.1]) σ⟩⟩

end Marginals

/-- In the exceptional dimension the two integrated laws below
are normalized to probability before applying the triangle inequality. -/
structure Patch (Q : Submodule ℝ F) (u : G) (e : F) (S : F →ₗ[ℝ] G) where
  A : Law u e
  tail : Law u e
  pair : Law u e
  equatorial : F → F
  mean : F → F
  weighted : F → F
  reflected : F → F
  lebesgue : F → F
  fixed : ∀ f, A.op (S f) = f + (2:ℝ) • equatorial f
  tailLaw : ∀ f, tail.op (S f) = reflected f + (2:ℝ) • lebesgue f -
    (6:ℝ) • weighted f + (2:ℝ) • mean f
  pairLaw : ∀ f, (2:ℝ) • pair.op (S f) = (2:ℝ) • equatorial f + reflected f +
    (2:ℝ) • lebesgue f + (3/2:ℝ) • weighted f + (1/2:ℝ) • mean f
  constants : ∀ f, mean f ∈ Q
  second : ∀ f, weighted f ∈ Q

namespace Patch
variable (m : Patch Q u e S)

theorem cancellation (f : F) :
    m.A.op (S f) + m.tail.op (S f) - (2:ℝ) • m.pair.op (S f) =
    f - ((15/2:ℝ) • m.weighted f - (3/2:ℝ) • m.mean f) := by
  rw [m.fixed, m.tailLaw, m.pairLaw]
  module

theorem bound (g : G) : ‖m.A.op g + m.tail.op g - (2:ℝ) • m.pair.op g‖ ≤ 4*‖g‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [norm_add_le (m.A.op g) (m.tail.op g), m.A.bound g, m.tail.bound g, m.pair.bound g]

def split : Split Q u S 4 4 where
  main := m.A.op + m.tail.op - (2:ℝ) • m.pair.op
  common := 0
  small := m.bound
  total g := by rw [ContinuousLinearMap.zero_apply, add_zero]; exact m.bound g
  mass := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, m.A.unit, m.tail.unit,
      m.pair.unit]
    module
  shared _ := Q.zero_mem
  residual f := by
    rw [ContinuousLinearMap.zero_apply, add_zero]
    change f - (m.A.op (S f) + m.tail.op (S f) - (2:ℝ) • m.pair.op (S f)) ∈ Q
    rw [m.cancellation, sub_sub_cancel]
    exact Q.sub_mem (Q.smul_mem _ (m.second _)) (Q.smul_mem _ (m.constants _))

include m in
theorem quotient_four : Split.quotient Q u S ≤ 4 :=
  m.split.quotient_bound (by norm_num)

end Patch

/-- Isotropy expressed on the degree-zero and degree-one latitude tests. -/
structure Isotropic (d : ℝ) (S : F →ₗ[ℝ] G) (mean weighted : F → F)
    (μ : F →L[ℝ] ℝ) (h : G →L[ℝ] ℝ) : Prop where
  probability : ‖μ‖ ≤ 1
  haar : ‖h‖ ≤ 1
  mass : ∀ f, d * μ (mean f) = h (S f)
  moment : ∀ f, d * μ (weighted f) = μ (mean f)

namespace Split
variable {U V d : ℝ} (k : Split Q u S U V)
    {μ : F →L[ℝ] ℝ} {h : G →L[ℝ] ℝ}

/-- The probability lift restores the missing Haar term rather than
taking a difference of two independently lifted probabilities. -/
def probabilityLift (μ : F →L[ℝ] ℝ) (h : G →L[ℝ] ℝ) (d : ℝ) :=
  μ.comp (k.main + k.common) + d⁻¹ • h

theorem restore (hd : 0 < d) (trace : ∀ f, d * μ (k.projection f) = h (S f)) (f : F) :
    k.probabilityLift μ h d (S f) = μ f := by
  have ht := trace f
  unfold projection at ht
  rw [map_sub] at ht
  change μ (k.main (S f) + k.common (S f)) + d⁻¹ * h (S f) = _
  rw [← ht, inv_mul_cancel_left₀ hd.ne']
  abel

theorem probability_norm (hd : 0 < d) (hv : 0 ≤ V) (hm : ‖μ‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    ‖k.probabilityLift μ h d‖ ≤ V + 1/d := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖μ (k.main g + k.common g) + d⁻¹ • h g‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs d⁻¹, abs_of_pos (inv_pos.mpr hd), add_mul, one_div]
  exact add_le_add (((μ.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hm)).trans (k.total g))
    (mul_le_mul_of_nonneg_left ((h.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hh)) (inv_pos.mpr hd).le)

theorem frame_bound (hd : 0 < d) (hv : 0 ≤ V) (hm : ‖μ‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (trace : ∀ f, d * μ (k.projection f) = h (S f)) (f : F) :
    |d * μ f| ≤ (d * V + 1) * ‖S f‖ := by
  rw [abs_mul, abs_of_pos hd, ← k.restore hd trace f, ← Real.norm_eq_abs]
  have hl := k.probability_norm hd hv hm hh
  refine (mul_le_mul_of_nonneg_left (((k.probabilityLift μ h d).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) hd.le).trans_eq ?_
  rw [← mul_assoc, mul_add, mul_one_div, div_self hd.ne']

end Split

namespace Marginals
variable {p : Plan} (m : Marginals p Q u e S) {μ : F →L[ℝ] ℝ} {h : G →L[ℝ] ℝ}

theorem trace_identity (i : Isotropic p.d S m.mean m.weighted μ h) (f : F) :
    (p.d:ℝ) * μ (m.split.projection f) = h (S f) := by
  change (p.d:ℝ) * μ (f - (m.A.op (S f) - p.L • m.B.op (S f) +
    (p.L-1) • m.H.op (S f))) = _
  rw [m.cancellation, sub_sub_cancel, ← i.mass]
  unfold haarProjection
  simp only [map_smul, map_sub, smul_eq_mul]
  linear_combination (p.d:ℝ) * (p.d * p.a + 1) * i.moment f

theorem parseval_linear (i : Isotropic p.d S m.mean m.weighted μ h) (f : F) :
    |(p.d:ℝ) * μ f| ≤ (if p.n = 2 then 3*(p.d:ℝ)+13 else 4*(p.d:ℝ)+9) * ‖S f‖ := by
  have hd : (0:ℝ) < p.d := by linarith [p.dimension]
  refine (m.split.frame_bound hd (by linarith [p.bounds.1]) i.probability i.haar
    (m.trace_identity i) f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  split
  · exact (p.bounds.2.2.1 ‹_›).2
  · exact (p.bounds.2.2.2 (by have := p.valid; omega)).2

end Marginals

theorem Patch.parseval_thirteen (m : Patch Q u e S) {μ : F →L[ℝ] ℝ} {h : G →L[ℝ] ℝ}
    (i : Isotropic 3 S m.mean m.weighted μ h) (f : F) : |3 * μ f| ≤ 13 * ‖S f‖ := by
  have tr (g : F) : 3 * μ (m.split.projection g) = h (S g) := by
    change 3 * μ (g - (m.A.op (S g) + m.tail.op (S g) - (2:ℝ) • m.pair.op (S g) + 0)) = _
    rw [add_zero, m.cancellation, sub_sub_cancel, ← i.mass]
    simp only [map_smul, map_sub, smul_eq_mul]
    linarith [i.moment g]
  convert m.split.frame_bound (by norm_num : (0:ℝ) < 3) (by norm_num)
    i.probability i.haar tr f using 2
  norm_num
end ProjectiveMomentLifting.Grouped
