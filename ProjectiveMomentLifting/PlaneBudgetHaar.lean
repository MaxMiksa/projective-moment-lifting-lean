import ProjectiveMomentLifting.PlaneBudget

noncomputable section
namespace ProjectiveMomentLifting.PlaneBudget
open MeasureTheory Haar
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] {m r d : ℕ}
local notation "G" => unitary (E →L[𝕜] E)

def pairTest (b : OrthonormalBasis (Index m r) 𝕜 E) (q : 𝕜) (f : E → ℝ)
    (i : Fin m) (u : G) :=
  defect q f (u.val (b (left i))) (u.val (b (rightCol i)))

theorem exchange (b : OrthonormalBasis (Index m r) 𝕜 E) (q : 𝕜) (f : E → ℝ)
    (i j : Fin m) :
    (∫ u, |pairTest b q f i u| ∂uniform G) = ∫ u, |pairTest b q f j u| ∂uniform G := by
  let e : Equiv.Perm (Index m r) := Equiv.sumCongr
    (Equiv.sumCongr (Equiv.swap j i) (Equiv.swap j i)) (Equiv.refl _)
  let c := b.reindex e.symm
  let v : G := unitary.linearIsometryEquiv.symm (b.repr.trans c.repr.symm)
  have hv (k : Index m r) : v.val (b k) = b (e k) := by
    change (b.repr.trans c.repr.symm) (b k) = _
    rw [show b (e k) = c k by simp [c,OrthonormalBasis.reindex_apply]]
    apply c.repr.injective
    simp
  rw [← integral_mul_right_eq_self (μ := uniform G) (fun u => |pairTest b q f j u|) v]
  apply integral_congr_ae
  filter_upwards with u
  change _ = |defect q f (u.val (v.val (b (left j)))) (u.val (v.val (b (rightCol j))))|
  rw [hv,hv,show e (left j) = left i by simp [e,left],
    show e (rightCol j) = rightCol i by simp [e,rightCol]]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional 𝕜 E] in
theorem measurable_pair (b : OrthonormalBasis (Index m r) 𝕜 E) (q : 𝕜)
    {f : E → ℝ} (hf : Measurable f) (i : Fin m) : Measurable (pairTest b q f i) := by
  have hl := eval_cont (𝕜 := 𝕜) (b (left i))
  have hr := eval_cont (𝕜 := 𝕜) (b (rightCol i))
  exact ((hf.comp hl.measurable).add (hf.comp hr.measurable)).sub
    ((hf.comp ((hl.add hr).const_smul q).measurable).add
      (hf.comp ((hl.sub hr).const_smul q).measurable))

theorem budget (b : OrthonormalBasis (Index m r) 𝕜 E)
    (hd : d = m+m+r) (hr : r ≤ m) {q : 𝕜} (hq : conj q * q * 2 = 1)
    {f : E → ℝ} (hf : Measurable f) {B : ℝ}
    (h : ∀ v : OrthonormalBasis (Fin d) 𝕜 E, |∑ i, f (v i)| ≤ B)
    (i : Fin m) :
    (∀ u : G, |pairTest b q f i u| ≤ 2*B) ∧
    (d:ℝ) * (∫ u, |pairTest b q f i u| ∂uniform G) ≤ 6*B := by
  letI : Nonempty (Index m r) := ⟨left i⟩
  have hb (v : Index m r → E) (hv : Orthonormal 𝕜 v) : |∑ k, f (v k)| ≤ B := by
    have hc : Fintype.card (Index m r) = Module.finrank 𝕜 E :=
      (Module.finrank_eq_card_basis b.toBasis).symm
    let w := OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank hc).ge
    let e : Index m r ≃ Fin d := Fintype.equivOfCardEq (by simp [Index,hd])
    have hh := h (w.reindex e)
    rw [← e.sum_comp] at hh
    simpa [OrthonormalBasis.reindex_apply,w] using hh
  have hs (u : G) : ∑ k, |pairTest b q f k u| ≤ 2*B :=
    simultaneous hq (OrbitLaw.rotate_basis b.orthonormal u) hb
  have hp (k : Fin m) (u : G) : |pairTest b q f k u| ≤ 2*B :=
    (Finset.single_le_sum (f := fun j => |pairTest b q f j u|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ k)).trans (hs u)
  refine ⟨hp i,?_⟩
  have hi (k : Fin m) (_ : k ∈ Finset.univ) :
      Integrable (fun u => |pairTest b q f k u|) (uniform G) :=
    OrbitLaw.bounded_integral (continuous_abs.measurable.comp (measurable_pair b q hf k))
      (fun u => by rw [abs_abs]; exact hp k u)
  have hu := integral_mono (integrable_finset_sum _ hi)
    (integrable_const (2*B)) hs
  rw [integral_finset_sum _ hi] at hu
  simp_rw [fun k => exchange b q f k i] at hu
  simp at hu
  have he : (d:ℝ) ≤ 3*m := by exact_mod_cast (show d ≤ 3*m by omega)
  have hn : 0 ≤ ∫ u, |pairTest b q f i u| ∂uniform G :=
    integral_nonneg fun _ => abs_nonneg _
  nlinarith

end ProjectiveMomentLifting.PlaneBudget
