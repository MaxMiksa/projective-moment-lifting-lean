import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Extremal identities on the range of the basis-sum map. -/

noncomputable section
namespace ProjectiveMomentLifting.Parseval

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Submodule ℝ Y} {I : Type*}

/-- Costs are norms of extensions to the ambient space of basis functions. -/
def costs (f : P →L[ℝ] ℝ) : Set ℝ :=
  {r | ∃ g : Y →L[ℝ] ℝ, (∀ x : P, g x = f x) ∧ ‖g‖ = r}

def cost (f : P →L[ℝ] ℝ) := sInf (costs f)

theorem least_cost (f : P →L[ℝ] ℝ) : IsLeast (costs f) ‖f‖ := by
  refine ⟨Real.exists_extension_norm_eq P f, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  apply f.opNorm_le_bound (norm_nonneg g)
  intro x
  rw [← hg]
  exact g.le_opNorm x

theorem cost_eq (f : P →L[ℝ] ℝ) : cost f = ‖f‖ :=
  (least_cost f).csInf_eq

def peak (F : I → P →L[ℝ] ℝ) := ⨆ i, ‖F i‖

theorem peak_spec [Nontrivial P] [Nonempty I] (F : I → P →L[ℝ] ℝ)
    (hb : ∃ C, ∀ i, ‖F i‖ ≤ C) :
    IsLeast {C : ℝ | ∀ i x, |F i x| ≤ C * ‖x‖} (peak F) := by
  constructor
  · intro i x
    rw [← Real.norm_eq_abs]
    exact (F i).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right
      (le_ciSup (show BddAbove (Set.range (fun j => ‖F j‖)) from
        ⟨hb.choose, by rintro _ ⟨j, rfl⟩; exact hb.choose_spec j⟩) i) (norm_nonneg x))
  · intro C hC
    obtain ⟨x,hx⟩ := exists_ne (0 : P)
    have hc := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hC (Classical.arbitrary I) x)) (norm_pos_iff.mpr hx)
    exact ciSup_le fun i => (F i).opNorm_le_bound hc fun y => by
      rw [Real.norm_eq_abs]; exact hC i y

theorem peak_cost [Nonempty I] (F : I → P →L[ℝ] ℝ)
    (hb : ∃ C, ∀ i, ‖F i‖ ≤ C) {d : ℝ} (hd : 0 < d) :
    peak F = d * ⨆ i, cost (d⁻¹ • F i) := by
  have e (i : I) : cost (d⁻¹ • F i) = ‖F i‖ / d := by
    rw [cost_eq]
    have eq (x : P) : ‖(d⁻¹ • F i) x‖ = ‖F i x‖ / d := by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hd), Real.norm_eq_abs, div_eq_inv_mul]
    apply le_antisymm
    · apply (d⁻¹ • F i).opNorm_le_bound (div_nonneg (norm_nonneg (F i)) hd.le)
      intro x
      rw [eq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((F i).le_opNorm x) hd.le
    · apply (div_le_iff₀ hd).mpr
      apply (F i).opNorm_le_bound (mul_nonneg (norm_nonneg (d⁻¹ • F i)) hd.le)
      intro x
      have h := (d⁻¹ • F i).le_opNorm x
      rw [eq, div_le_iff₀ hd] at h
      rwa [mul_right_comm]
  simp_rw [e]
  obtain ⟨C,hC⟩ := hb
  have b : BddAbove (Set.range fun i => ‖F i‖) := by
    exact ⟨C, by rintro _ ⟨i,rfl⟩; exact hC i⟩
  have b' : BddAbove (Set.range fun i => ‖F i‖ / d) := by
    refine ⟨C / d, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact div_le_div_of_nonneg_right (hC i) hd.le
  rw [mul_comm, ← div_eq_iff hd.ne']
  exact le_antisymm ((div_le_iff₀ hd).mpr (ciSup_le fun i =>
    (div_le_iff₀ hd).mp (le_ciSup b' i))) (ciSup_le fun i =>
      div_le_div_of_nonneg_right (le_ciSup b i) hd.le)

/-- A lift of the centered probability is corrected by a single Haar term. -/
theorem probability_lift (f : P →L[ℝ] ℝ) (J haar : Y →L[ℝ] ℝ)
    {d V : ℝ} (hd : 0 < d) (hj : ‖J‖ ≤ V) (hh : ‖haar‖ ≤ 1)
    (centered : ∀ x : P, J x = f x - haar x / d) :
    (∀ x : P, (J + d⁻¹ • haar) x = f x) ∧ cost f ≤ V + 1 / d := by
  have he (x : P) : (J + d⁻¹ • haar) x = f x := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      centered, div_eq_inv_mul, sub_add_cancel]
  have hb : ‖d⁻¹ • haar‖ ≤ 1 / d := by
    apply (d⁻¹ • haar).opNorm_le_bound (one_div_pos.mpr hd).le
    intro x
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hd), one_div, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((haar.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) hh)) (inv_pos.mpr hd).le
  refine ⟨he, ?_⟩
  rw [cost_eq]
  exact ((least_cost f).2 (show ‖J + d⁻¹ • haar‖ ∈ costs f from
    ⟨_,he,rfl⟩)).trans ((norm_add_le J (d⁻¹ • haar)).trans (add_le_add hj hb))

variable {B M : Type*}

/-- Basis sums have the uniform norm. The slice includes all bases.
The last field transports tests and frame evaluations to any chosen basis. -/
structure Slice (P : Submodule ℝ Y) (B M : Type*) where
  one : P
  unit : ‖one‖ = 1
  T : M → P →L[ℝ] ℝ
  mass : ∀ i, T i one = 1
  bounded : ∃ C, ∀ i, ‖T i‖ ≤ C
  basis : B → M
  contract : ∀ b, ‖T (basis b)‖ ≤ 1
  ends : ∀ x : P, ∃ (b e : B) (c : ℝ),
    T (basis b) x = c - ‖x - c • one‖ ∧ T (basis e) x = c + ‖x - c • one‖
  varies : ∃ (x : P) (b e : B), T (basis b) x ≠ T (basis e) x
  move : ∀ b a : B, ∃ (U : P → P) (σ : M → M),
    (∀ x, ‖U x‖ = ‖x‖) ∧ σ (basis b) = basis a ∧ ∀ i x, T (σ i) (U x) = T i x

namespace Slice
variable (S : Slice P B M) [Nonempty M] [Nontrivial P]

def anchor (a : B) (i : M) := S.T i - S.T (S.basis a)
def diff (ij : M × M) := S.T ij.1 - S.T ij.2
def cIso (d : ℝ) (a : B) := ⨆ i, cost (d⁻¹ • S.anchor a i)

omit [Nonempty M] [Nontrivial P] in
theorem bounded_diff : ∃ C, ∀ ij, ‖S.diff ij‖ ≤ C := by
  obtain ⟨C,h⟩ := S.bounded
  exact ⟨C+C, fun ij => (norm_sub_le (S.T ij.1) (S.T ij.2)).trans (add_le_add (h ij.1) (h ij.2))⟩

omit [Nonempty M] [Nontrivial P] in
theorem bounded_anchor (a : B) : ∃ C, ∀ i, ‖S.anchor a i‖ ≤ C := by
  obtain ⟨C,h⟩ := S.bounded_diff
  exact ⟨C, fun i => h (i,S.basis a)⟩

theorem transport (a b : B) (i : M) (x : P) :
    |S.T i x - S.T (S.basis b) x| ≤ peak (S.anchor a) * ‖x‖ := by
  obtain ⟨U,σ,hu,ha,ht⟩ := S.move b a
  have h := (peak_spec _ (S.bounded_anchor a)).1 (σ i) (U x)
  change |S.T (σ i) (U x) - S.T (S.basis a) (U x)| ≤ _ at h
  rwa [← ha, ht, ht, hu] at h

omit [Nonempty M] [Nontrivial P] in
theorem eval_bound (b : B) (x : P) : |S.T (S.basis b) x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact ((S.T _).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (S.contract b))

omit [Nonempty M] [Nontrivial P] in
theorem shift (i : M) (x : P) (c : ℝ) :
    S.T i (x - c • S.one) = S.T i x - c := by
  rw [map_sub, map_smul, S.mass, smul_eq_mul, mul_one]

def radius (x : P) := ⨅ c : ℝ, ‖x - c • S.one‖

omit [Nonempty M] [Nontrivial P] in
theorem center (x : P) : ∃ (b e : B) (c : ℝ),
    ‖x - c • S.one‖ = S.radius x ∧
    S.T (S.basis b) x = c - S.radius x ∧
    S.T (S.basis e) x = c + S.radius x ∧
    |c| + S.radius x ≤ ‖x‖ := by
  obtain ⟨b,e,c,hl,hu⟩ := S.ends x
  have he : ‖x - c • S.one‖ = S.radius x := by
    apply le_antisymm
    · apply le_ciInf
      intro t
      have l := S.eval_bound b (x - t • S.one)
      have u := S.eval_bound e (x - t • S.one)
      rw [S.shift, hl] at l
      rw [S.shift, hu] at u
      linarith [(abs_le.mp l).1, (abs_le.mp u).2]
    · exact ciInf_le ⟨0, by rintro _ ⟨t,rfl⟩; exact norm_nonneg _⟩ c
  rw [he] at hl hu
  refine ⟨b,e,c,he,hl,hu,?_⟩
  have l := (abs_le.mp (S.eval_bound b x)).1
  have u := (abs_le.mp (S.eval_bound e x)).2
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith

omit [Nonempty M] [Nontrivial P] in
theorem positive_radius : ∃ x, 0 < S.radius x := by
  obtain ⟨x,b,e,h⟩ := S.varies
  obtain ⟨_,_,c,he,_⟩ := S.center x
  refine ⟨x, ?_⟩
  rw [← he, norm_pos_iff, sub_ne_zero]
  intro hx
  apply h
  rw [hx, map_smul, map_smul, S.mass, S.mass]

theorem two_le_anchor (a : B) : 2 ≤ peak (S.anchor a) := by
  obtain ⟨x,hx⟩ := S.positive_radius
  obtain ⟨b,e,c,he,hl,hu,_⟩ := S.center x
  have h := S.transport a b (S.basis e) (x - c • S.one)
  rw [S.shift, S.shift, he, hl, hu] at h
  apply le_of_mul_le_mul_right _ hx
  linarith [(abs_le.mp h).2]

theorem anchor_offset (a : B) : peak (S.anchor a) = peak S.T + 1 := by
  apply le_antisymm
  · apply (peak_spec _ (S.bounded_anchor a)).2
    intro i x
    change |S.T i x - S.T (S.basis a) x| ≤ _
    rw [add_mul, one_mul]
    exact (abs_sub _ _).trans
      (add_le_add ((peak_spec _ S.bounded).1 i x) (S.eval_bound a x))
  · rw [← le_sub_iff_add_le]
    apply (peak_spec _ S.bounded).2
    intro i x
    obtain ⟨b,e,c,he,hl,hu,hc⟩ := S.center x
    have l := S.transport a b i (x - c • S.one)
    have u := S.transport a e i (x - c • S.one)
    rw [S.shift, S.shift, he, hl] at l
    rw [S.shift, S.shift, he, hu] at u
    have h := mul_le_mul_of_nonneg_left
      (show S.radius x ≤ ‖x‖ by linarith [abs_nonneg c])
      (sub_nonneg.mpr (S.two_le_anchor a))
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp l).2, (abs_le.mp u).1,
      le_abs_self c, neg_le_abs c]

/-- Pairwise differences compute the oscillation without requiring frame extrema. -/
def floatingRatios : Set ℝ :=
  {r | ∃ (x : P) (i j : M), 0 < S.radius x ∧
    |S.T i x - S.T j x| / (2 * S.radius x) = r}

def floating := sSup S.floatingRatios

theorem floating_peak : S.floating = peak S.diff / 2 := by
  have lub : IsLUB S.floatingRatios (peak S.diff / 2) := by
    constructor
    · rintro _ ⟨x,i,j,hx,rfl⟩
      obtain ⟨_,_,c,he,_⟩ := S.center x
      have h := (peak_spec _ S.bounded_diff).1 (i,j) (x - c • S.one)
      change |S.T i _ - S.T j _| ≤ _ at h
      rw [S.shift, S.shift, sub_sub_sub_cancel_right, he] at h
      apply (div_le_iff₀ (by linarith : 0 < 2 * S.radius x)).mpr
      linarith
    · intro C hC
      obtain ⟨y,hy⟩ := S.positive_radius
      let m := Classical.arbitrary M
      have hc : 0 ≤ C := (div_nonneg (abs_nonneg _) (by linarith : 0 ≤ 2 * S.radius y)).trans
        (hC (show |S.T m y - S.T m y| / (2 * S.radius y) ∈ S.floatingRatios from
          ⟨y,m,m,hy,rfl⟩))
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      apply (peak_spec _ S.bounded_diff).2
      rintro ⟨i,j⟩ x
      change |S.T i x - S.T j x| ≤ _
      obtain ⟨_,_,c,he,_,_,hr⟩ := S.center x
      by_cases hx : 0 < S.radius x
      · have h := (div_le_iff₀ (by linarith : 0 < 2 * S.radius x)).mp
          (hC (show |S.T i x - S.T j x| / (2 * S.radius x) ∈ S.floatingRatios from
            ⟨x,i,j,hx,rfl⟩))
        linarith [mul_le_mul_of_nonneg_left
          (show S.radius x ≤ ‖x‖ by linarith [abs_nonneg c]) hc]
      · have hz : x = c • S.one := sub_eq_zero.mp (norm_eq_zero.mp
          (le_antisymm (he.le.trans (le_of_not_gt hx)) (norm_nonneg _)))
        rw [hz, map_smul, map_smul, S.mass, S.mass, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hc (by norm_num)) (norm_nonneg _)
  obtain ⟨x,hx⟩ := S.positive_radius
  exact lub.csSup_eq ⟨_,x,Classical.arbitrary M,Classical.arbitrary M,hx,rfl⟩

theorem floating_cost {d : ℝ} (hd : 0 < d) :
    S.floating = d / 2 * ⨆ ij, cost (d⁻¹ • S.diff ij) := by
  rw [S.floating_peak, peak_cost _ S.bounded_diff hd]
  ring

theorem floating_bounds (a : B) :
    (peak S.T + 1) / 2 ≤ S.floating ∧ S.floating ≤ peak S.T := by
  rw [S.floating_peak, ← S.anchor_offset a]
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (peak_spec _ (S.bounded_anchor a)).2
    exact fun i x => (peak_spec _ S.bounded_diff).1 (i,S.basis a) x
  · apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    apply (peak_spec _ S.bounded_diff).2
    rintro ⟨i,j⟩ x
    change |S.T i x - S.T j x| ≤ _
    exact (abs_sub _ _).trans (by linarith [(peak_spec _ S.bounded).1 i x, (peak_spec _ S.bounded).1 j x])


/-- A centered unit direction corresponds to a test with basis extrema zero and one. -/
def full (y : P) : Prop := ‖y‖ = 1 ∧
  (∃ b, S.T (S.basis b) y = -1) ∧ (∃ e, S.T (S.basis e) y = 1)

def normalized (y : P) := (2 : ℝ)⁻¹ • (y + S.one)

omit [Nonempty M] [Nontrivial P] in
theorem full_neg {y : P} (h : S.full y) : S.full (-y) := by
  obtain ⟨hn,⟨b,hb⟩,⟨e,he⟩⟩ := h
  exact ⟨by rw [norm_neg, hn],⟨e,by rw [map_neg, he]⟩,⟨b,by rw [map_neg, hb, neg_neg]⟩⟩

omit [Nonempty M] [Nontrivial P] in
theorem normalize {x : P} (hx : 0 < S.radius x) :
    ∃ c : ℝ, S.full ((S.radius x)⁻¹ • (x - c • S.one)) := by
  obtain ⟨b,e,c,he,hl,hu,_⟩ := S.center x
  refine ⟨c,?_,⟨b,?_⟩,⟨e,?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), he, inv_mul_cancel₀ hx.ne']
  · rw [map_smul, smul_eq_mul, S.shift, hl, sub_right_comm, sub_self, zero_sub,
      mul_neg, inv_mul_cancel₀ hx.ne']
  · rw [map_smul, smul_eq_mul, S.shift, hu, add_sub_cancel_left, inv_mul_cancel₀ hx.ne']

omit [Nonempty M] in
theorem normalized_peak [Nonempty I] (F : I → P →L[ℝ] ℝ)
    (hb : ∃ C, ∀ i, ‖F i‖ ≤ C) (hz : ∀ i, F i S.one = 0) :
    IsLUB {r : ℝ | ∃ y i, S.full y ∧ F i (S.normalized y) - 1 = r}
      (peak F / 2 - 1) := by
  have ev (i : I) (y : P) : F i (S.normalized y) = F i y / 2 := by
    rw [normalized, map_smul, smul_eq_mul, map_add, hz, add_zero, div_eq_inv_mul]
  constructor
  · rintro _ ⟨y,i,hy,rfl⟩
    have h := (peak_spec _ hb).1 i y
    rw [hy.1, mul_one] at h
    rw [ev]
    linarith [(abs_le.mp h).2]
  · intro C hC
    have bound (y : P) (hy : S.full y) (i : I) : |F i y| ≤ (C + 1) * 2 := by
      have u := hC (show F i (S.normalized y) - 1 ∈
        {r : ℝ | ∃ z j, S.full z ∧ F j (S.normalized z) - 1 = r} from ⟨y,i,hy,rfl⟩)
      have l := hC (show F i (S.normalized (-y)) - 1 ∈
        {r : ℝ | ∃ z j, S.full z ∧ F j (S.normalized z) - 1 = r} from
          ⟨-y,i,S.full_neg hy,rfl⟩)
      rw [ev] at u
      rw [ev, map_neg] at l
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨w,hw⟩ := S.positive_radius
    obtain ⟨_,hy⟩ := S.normalize hw
    have hc := (abs_nonneg _).trans (bound _ hy (Classical.arbitrary I))
    rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (peak_spec _ hb).2
    intro i x
    obtain ⟨_,_,c,he,_,_,hr⟩ := S.center x
    by_cases hx : 0 < S.radius x
    · obtain ⟨t,ht⟩ := S.normalize hx
      have h := bound _ ht i
      rw [map_smul, smul_eq_mul, map_sub, map_smul, hz, smul_zero, sub_zero,
        abs_mul, abs_of_pos (inv_pos.mpr hx), ← div_eq_inv_mul, div_le_iff₀ hx] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg c]) hc)
    · have eq : x = c • S.one := sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm (he.le.trans (le_of_not_gt hx)) (norm_nonneg _)))
      rw [eq, map_smul, hz, smul_zero, abs_zero]
      exact mul_nonneg hc (norm_nonneg _)

def jointExcess : Set ℝ := {r | ∃ (y : P) (i j : M), S.full y ∧
  -S.T j (S.normalized y) + (S.T i (S.normalized y) - 1) = r}

theorem floating_excess : S.floating = 1 + sSup S.jointExcess := by
  have h := S.normalized_peak S.diff S.bounded_diff (by
    rintro ⟨i,j⟩
    change S.T i S.one - S.T j S.one = 0
    rw [S.mass, S.mass, sub_self])
  have eq : S.jointExcess =
      {r : ℝ | ∃ y ij, S.full y ∧ S.diff ij (S.normalized y) - 1 = r} := by
    ext r
    constructor
    · rintro ⟨y,i,j,hy,rfl⟩
      refine ⟨y,(i,j),hy,?_⟩
      simp only [diff, ContinuousLinearMap.sub_apply]
      ring
    · rintro ⟨y,⟨i,j⟩,hy,rfl⟩
      refine ⟨y,i,j,hy,?_⟩
      simp only [diff, ContinuousLinearMap.sub_apply]
      ring
  obtain ⟨x,hx⟩ := S.positive_radius
  obtain ⟨_,hy⟩ := S.normalize hx
  rw [S.floating_peak, eq, h.csSup_eq ⟨_,_,Classical.arbitrary (M × M),hy,rfl⟩]
  ring


def upperExcess : Set ℝ := {r | ∃ (y : P) (i : M), S.full y ∧
  S.T i (S.normalized y) - 1 = r}

def lowerExcess : Set ℝ := {r | ∃ (y : P) (i : M), S.full y ∧
  -S.T i (S.normalized y) = r}

omit [Nonempty M] [Nontrivial P] in
theorem normalized_eval (i : M) (y : P) :
    S.T i (S.normalized y) = (S.T i y + 1) / 2 := by
  rw [normalized, map_smul, smul_eq_mul, map_add, S.mass, div_eq_inv_mul]

omit [Nonempty M] [Nontrivial P] in
theorem reflect_excess : S.lowerExcess = S.upperExcess := by
  ext r
  constructor <;> rintro ⟨y,i,hy,rfl⟩ <;> refine ⟨-y,i,S.full_neg hy,?_⟩ <;>
    rw [S.normalized_eval, S.normalized_eval, map_neg] <;> ring

theorem fixed_excess (a : B) : peak S.T = 1 + 2 * sSup S.upperExcess := by
  have h := S.normalized_peak (S.anchor a) (S.bounded_anchor a) (by
    intro i
    change S.T i S.one - S.T (S.basis a) S.one = 0
    rw [S.mass, S.mass, sub_self])
  have lub : IsLUB S.upperExcess (peak (S.anchor a) / 2 - 1) := by
    constructor
    · rintro _ ⟨y,i,⟨hn,⟨b,hb⟩,_⟩,rfl⟩
      have u := S.transport a b i y
      rw [hn, hb, mul_one] at u
      rw [S.normalized_eval]
      linarith [(abs_le.mp u).2]
    · intro C hC
      apply h.2
      rintro _ ⟨y,i,hy,rfl⟩
      have u := hC (show S.T i (S.normalized y) - 1 ∈ S.upperExcess from ⟨y,i,hy,rfl⟩)
      have l := (abs_le.mp (S.eval_bound a y)).1
      rw [hy.1] at l
      change S.T i (S.normalized y) - S.T (S.basis a) (S.normalized y) - 1 ≤ C
      rw [S.normalized_eval (S.basis a)]
      linarith
  obtain ⟨x,hx⟩ := S.positive_radius
  obtain ⟨_,hy⟩ := S.normalize hx
  rw [lub.csSup_eq ⟨_,_,Classical.arbitrary M,hy,rfl⟩, S.anchor_offset]
  ring

theorem anchor_independent {d : ℝ} (hd : 0 < d) (a b : B) :
    S.cIso d a = S.cIso d b := by
  apply mul_left_cancel₀ hd.ne'
  rw [cIso, cIso, ← peak_cost _ (S.bounded_anchor a) hd,
    ← peak_cost _ (S.bounded_anchor b) hd, S.anchor_offset, S.anchor_offset]

variable {X : Type*} {H : Submodule ℝ (X → ℝ)}

/-- Realization by bounded ray tests. The range is taken before completion. -/
structure Tests (S : Slice P B M) (H : Submodule ℝ (X → ℝ)) (d : ℝ) where
  pos : 0 < d
  sum : H →ₗ[ℝ] P
  onto : Function.Surjective sum
  base : H
  base_val : ∀ z, base.val z = 1 / d
  base_sum : sum base = S.one
  lower : ∀ h : H, ∃ A : ℝ, 0 < A ∧ ∀ z, -A ≤ h.val z

namespace Tests
variable {S : Slice P B M} {d : ℝ} (A : Tests S H d)

def ratios (D : H → Prop) : Set ℝ :=
  {r | ∃ (h : H) (i : M), D h ∧ 0 < ‖A.sum h - S.one‖ ∧
    |S.T i (A.sum h) - 1| / ‖A.sum h - S.one‖ = r}

def gammaSigned := sSup (A.ratios fun _ => True)
def gamma := sSup (A.ratios fun h => ∀ z, 0 ≤ h.val z)

omit [Nonempty M] [Nontrivial P] in
theorem realize (x : P) : ∃ (h : H) (t : ℝ), 0 < t ∧
    (∀ z, 0 ≤ h.val z) ∧ A.sum h - S.one = t • x := by
  obtain ⟨g,rfl⟩ := A.onto x
  obtain ⟨K,hK,hg⟩ := A.lower g
  have hd := A.pos
  let t := (1 / d) / K
  have ht : 0 < t := div_pos (one_div_pos.mpr hd) hK
  refine ⟨A.base + t • g,t,ht,?_,?_⟩
  · intro z
    change 0 ≤ A.base.val z + t * g.val z
    rw [A.base_val]
    have he : t * K = 1 / d := div_mul_cancel₀ _ hK.ne'
    linarith [mul_le_mul_of_nonneg_left (hg z) ht.le]
  · rw [map_add, map_smul, A.base_sum, add_sub_cancel_left]

omit [Nonempty M] [Nontrivial P] in
theorem ratio_mem (x : P) (hx : 0 < ‖x‖) (i : M) :
    |S.T i x| / ‖x‖ ∈ A.ratios (fun h => ∀ z, 0 ≤ h.val z) := by
  obtain ⟨h,t,ht,hp,he⟩ := A.realize x
  refine ⟨h,i,hp,?_,?_⟩
  · rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_pos ht hx
  · have e := congrArg (S.T i) he
    rw [map_sub, S.mass, map_smul, smul_eq_mul] at e
    rw [e, he, norm_smul, Real.norm_eq_abs, abs_of_pos ht, abs_mul, abs_of_pos ht,
      mul_div_mul_left _ _ ht.ne']

omit [Nonempty M] [Nontrivial P] in
theorem ratios_equal :
    A.ratios (fun h => ∀ z, 0 ≤ h.val z) = A.ratios (fun _ => True) := by
  ext r
  constructor
  · rintro ⟨h,i,_,hp,rfl⟩
    exact ⟨h,i,trivial,hp,rfl⟩
  · rintro ⟨h,i,_,hp,rfl⟩
    have hr := A.ratio_mem _ hp i
    rwa [map_sub, S.mass] at hr

omit [Nonempty M] [Nontrivial P] in
theorem nonnegative_eq_signed : A.gamma = A.gammaSigned :=
  congrArg sSup A.ratios_equal

theorem gamma_peak : A.gamma = peak S.T := by
  let D := fun h : H => ∀ z, 0 ≤ h.val z
  let i := Classical.arbitrary M
  have hu : 0 < ‖S.one‖ := by rw [S.unit]; norm_num
  have h1 := A.ratio_mem _ hu i
  have lub : IsLUB (A.ratios D) (peak S.T) := by
    constructor
    · rintro _ ⟨h,j,_,hx,rfl⟩
      apply (div_le_iff₀ hx).mpr
      have e := (peak_spec _ S.bounded).1 j (A.sum h - S.one)
      rwa [map_sub, S.mass] at e
    · intro C hC
      apply (peak_spec _ S.bounded).2
      intro j x
      by_cases hx : x = 0
      · simp [hx]
      · have hp := norm_pos_iff.mpr hx
        exact (div_le_iff₀ hp).mp (hC (A.ratio_mem x hp j))
  exact lub.csSup_eq ⟨_,h1⟩

theorem gamma_cost :
    A.gamma = d * ⨆ i, cost (d⁻¹ • S.T i) :=
  A.gamma_peak.trans (peak_cost _ S.bounded A.pos)

theorem exact_offset (a : B) : A.gamma = d * S.cIso d a - 1 := by
  rw [A.gamma_peak, cIso, ← peak_cost _ (S.bounded_anchor a) A.pos, S.anchor_offset]
  ring

theorem signed_offset (a : B) : A.gammaSigned = d * S.cIso d a - 1 :=
  A.nonnegative_eq_signed.symm.trans (A.exact_offset a)

theorem gamma_excess (a : B) : A.gamma = 1 + 2 * sSup S.lowerExcess := by
  rw [A.gamma_peak, S.reflect_excess, S.fixed_excess a]

theorem floating_interval (a : B) :
    (A.gamma + 1) / 2 ≤ S.floating ∧ S.floating ≤ A.gamma := by
  rw [A.gamma_peak]
  exact S.floating_bounds a


/- Subtract the quadratic component and restore its mean before rescaling. -/
omit [Nonempty M] [Nontrivial P] in
theorem prescribed_ratios {V η : ℝ} (hη : 0 < η) (hv : 0 ≤ V)
    (small : η ≤ 1 / (d * V + 1))
    (projection : ∀ g : H, ‖A.sum g‖ = 1 → ∃ (q : H) (m : ℝ),
      A.sum q = m • S.one ∧ |m| ≤ 1 ∧ ∀ z, |g.val z - q.val z| ≤ V) :
    A.ratios (fun h => (∀ z, 0 ≤ h.val z) ∧ ‖A.sum h - S.one‖ = η) =
      A.ratios (fun _ => True) := by
  ext r
  constructor
  · rintro ⟨h,i,_,hp,rfl⟩
    exact ⟨h,i,trivial,hp,rfl⟩
  rintro ⟨h,i,_,hp,rfl⟩
  let x := A.sum h - S.one
  have hx : 0 < ‖x‖ := hp
  obtain ⟨g,hg⟩ := A.onto (‖x‖⁻¹ • x)
  have hu : ‖A.sum g‖ = 1 := by
    rw [hg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  obtain ⟨q,m,hq,hm,hr⟩ := projection g hu
  let f := A.base + η • (g - q + m • A.base)
  have hs : A.sum f - S.one = η • A.sum g := by
    simp only [f, map_add, map_smul, map_sub, hq, A.base_sum, sub_add_cancel,
      add_sub_cancel_left]
  have hn : ‖A.sum f - S.one‖ = η := by
    rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos hη, hu, mul_one]
  refine ⟨f,i,⟨?_,hn⟩,hn.symm ▸ hη,?_⟩
  · intro z
    change 0 ≤ A.base.val z + η * (g.val z - q.val z + m * A.base.val z)
    rw [A.base_val]
    have hd := A.pos
    have hv' : 0 < d * V + 1 := by linarith [mul_nonneg hd.le hv]
    have hb : η * (V + 1 / d) ≤ 1 / d := by
      apply le_of_mul_le_mul_right _ hd
      rw [div_mul_cancel₀ _ hd.ne', mul_assoc, add_mul, div_mul_cancel₀ _ hd.ne',
        mul_comm V d]
      exact (le_div_iff₀ hv').mp small
    have ht := mul_le_mul_of_nonneg_right (abs_le.mp hm).1 (one_div_pos.mpr hd).le
    have hl : -(V + 1 / d) ≤ g.val z - q.val z + m * (1 / d) := by
      linarith [(abs_le.mp (hr z)).1]
    linarith [mul_le_mul_of_nonneg_left hl hη.le]
  · have he := congrArg (S.T i) hs
    rw [map_sub, S.mass, map_smul, smul_eq_mul, hg, map_smul, smul_eq_mul] at he
    rw [he, hn, abs_mul, abs_of_pos hη, mul_div_cancel_left₀ _ hη.ne',
      abs_mul, abs_of_pos (inv_pos.mpr hx), div_eq_inv_mul]
    simp only [x, map_sub, S.mass]

end Tests
end Slice
end ProjectiveMomentLifting.Parseval
