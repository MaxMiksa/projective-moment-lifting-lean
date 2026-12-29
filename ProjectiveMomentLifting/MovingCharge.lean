import ProjectiveMomentLifting.MovingCurve

/-! The zero slots of a frame force an additional charge beyond
the unit atom. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Kernels ProjectiveModel Grouped Haar
open scoped InnerProductSpace

def threshold (d : ℕ) : ℝ := 1 + ((d:ℝ)-1)/(d-2 : ℝ)

open Classical in
def toll (d : ℕ) (t : ℝ) : ℝ :=
  if t = 1 then threshold d else if t = 0 then -(1/((d:ℝ)-2)) else 0

variable {d : ℕ}

theorem toll_abs (hd : 3 ≤ d) (t : ℝ) : |toll d t| ≤ 4 := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h' : 0 < (d:ℝ)-2 := by linarith
  unfold toll threshold
  have h₁ : ((d:ℝ)-1)/(d-2 : ℝ) ≤ 3 := (div_le_iff₀ h').mpr (by linarith)
  have h₂ : 0 ≤ ((d:ℝ)-1)/(d-2 : ℝ) := div_nonneg (by linarith) h'.le
  have h₃ : 1/((d:ℝ)-2) ≤ 4 := (div_le_iff₀ h').mpr (by linarith)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [div_pos zero_lt_one h']

theorem spike_sum (hd : 3 ≤ d) (t : Fin d → ℝ) (hp : ∀ i, 0 ≤ t i)
    (hs : ∑ i, t i = 1) (i : Fin d) (hi : t i = 1) :
    (∑ j, toll d (t j)) = 1 ∧ ∀ j, j ≠ i → t j = 0 := by
  classical
  have hz (j) (hj : j ≠ i) : t j = 0 := by
    have he := Finset.single_le_sum (s := Finset.univ.erase i) (f := t)
      (fun k _ => hp k) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),hs,hi] at he
    linarith [hp j]
  refine ⟨?_,hz⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,
    Finset.sum_congr (s₂ := Finset.univ.erase i) (g := fun _ => toll d 0) rfl
      (fun j hj => by rw [hz j (Finset.mem_erase.mp hj).1])]
  simp [toll,threshold,Finset.card_erase_of_mem (Finset.mem_univ i),
    Nat.cast_sub (by omega : 1 ≤ d)]
  <;> ring

theorem budget (hd : 3 ≤ d) (t : Fin d → ℝ) (hp : ∀ i, 0 ≤ t i)
    (hs : ∑ i, t i = 1) : |∑ i, toll d (t i)| ≤ 1 := by
  classical
  by_cases he : ∃ i, t i = 1
  · obtain ⟨i,hi⟩ := he
    rw [(spike_sum hd t hp hs i hi).1,abs_one]
  push_neg at he
  let Z := Finset.univ.filter (fun i => t i = 0)
  let P := Finset.univ.filter (fun i => ¬ t i = 0)
  have hb : 2 ≤ P.card := by
    obtain ⟨i,hi⟩ : P.Nonempty := by
      by_contra hn
      have hz (i) : t i = 0 := by
        by_contra h
        exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
      simp [hz] at hs
    apply le_of_not_gt
    intro hn
    apply he i
    rw [← hs]
    symm
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hj
    by_contra h
    exact hj (Finset.card_le_one.mp (by omega : P.card ≤ 1) j (Finset.mem_filter.mpr ⟨by simp,h⟩) i hi)
  have hc : Z.card + P.card = d := by
    have hu : Z ∪ P = Finset.univ := by ext i; simp [Z,P,Classical.em]
    have hi : Disjoint Z P := by simp [Z,P,Finset.disjoint_left]
    rw [← Finset.card_union_of_disjoint hi,hu,Finset.card_univ,Fintype.card_fin]
  have hr : (Z.card:ℝ) ≤ (d:ℝ)-2 := by
    have : (Z.card:ℝ)+2 ≤ d := by exact_mod_cast (show Z.card+2 ≤ d by omega)
    linarith
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h' : 0 < (d:ℝ)-2 := by linarith
  simp only [toll,if_neg (he _),← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change |(Z.card:ℝ)* -(1/((d:ℝ)-2))| ≤ _
  rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by positivity : 0 < 1/((d:ℝ)-2))]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ h',one_mul]
  exact hr

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _
local notation "X" => Rays c

theorem valid (p : Plan) : 3 ≤ p.d := by have := p.valid;omega

def charge (d : ℕ) (hd : 3 ≤ d) (x : X) : F X :=
  pack (fun z => toll d (height 𝕜 x.val z.val))
    (by
      have h := (height_cont (𝕜 := 𝕜) x.val).measurable.comp
        (measurable_subtype_coe (p := fun z => c.r z = z))
      exact Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const measurable_const))
    4 (fun _ => (Real.norm_eq_abs _).trans_le (toll_abs hd _))

theorem self (x : X) : value (charge c p.d (valid p) x) x = threshold p.d := by
  change toll p.d (height 𝕜 x.val x.val) = _
  simp [height,inner_self_eq_norm_sq_to_K,unit,toll]

include b in
theorem price (x : X) (y : Frames 𝕜 E p.d) :
    |value (score c (charge c p.d (valid p) x)) y| ≤ 1 := by
  rw [score,sumMap_eval]
  haveI : Nonempty (Fin p.d) := ⟨⟨0,by have := p.valid;omega⟩⟩
  let w := OrthonormalBasis.mk y.property
    (y.property.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin,← Concrete.dimension b])).ge
  have he (i) : value (charge c p.d (valid p) x) (ray c i y) =
      toll p.d (‖ip (w i) x.val‖^2) := by
    change toll p.d (height 𝕜 x.val (c.r (y.val i))) = _
    rw [OrbitLaw.section_height c.hs x.val (y.property.1 i),height,norm_inner_symm]
    simp only [w,OrthonormalBasis.coe_mk]
  simp_rw [he]
  exact budget (valid p) _ (fun _ => sq_nonneg _) (by rw [w.sum_sq_norm_inner,unit,one_pow])

end ProjectiveMomentLifting.Moving
