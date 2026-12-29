import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ProjectiveMomentLifting.Coupling
open Set
variable {ι V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Separation in the finite space of readings, with the exact radius. -/
theorem finite_fit [Fintype ι] (T : V →ₗ[ℝ] (ι → ℝ)) (g : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ c : ι → ℝ, (∀ v, ∑ i, c i * T v i = 0) →
      |∑ i, c i * g i| ≤ C * ∑ i, |c i|) :
    ∃ v, ∀ i, |g i - T v i| ≤ C := by
  classical
  let box := Set.univ.pi (fun i => Icc (g i-C) (g i+C))
  have hc : Convex ℝ box := convex_pi (fun _ _ => convex_Icc _ _)
  have hk : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  haveI := T.finiteDimensional_range
  by_contra! bad
  have dis : Disjoint box (↑(LinearMap.range T) : Set (ι → ℝ)) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨v,rfl⟩
    obtain ⟨i,hi⟩ := bad v
    have hi' := hy i (mem_univ _)
    exact not_le_of_gt hi (abs_le.mpr ⟨by linarith [hi'.2],by linarith [hi'.1]⟩)
  obtain ⟨L,a,b,lo,ab,hi⟩ := geometric_hahn_banach_compact_closed hc hk
    (LinearMap.range T).convex (LinearMap.range T).closed_of_finiteDimensional dis
  have bn : b < 0 := by simpa using hi 0 (LinearMap.range T).zero_mem
  have vanish (v : V) : L (T v) = 0 := by
    apply Classical.byContradiction
    intro ne
    have e := hi (T ((b / L (T v)) • v)) ⟨_,rfl⟩
    rw [map_smul,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at e
    exact lt_irrefl _ e
  let c := fun i => L (Pi.single i (1:ℝ))
  have eval (z : ι → ℝ) : ∑ i, c i * z i = L z := by
    have dec : ∑ i, z i • (Pi.single i (1:ℝ) : ι → ℝ) = z := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← dec,map_sum]
    simp [c,mul_comm]
  have e := (abs_le.mp (h c (fun v => (eval _).trans (vanish v)))).1
  let z := fun i => if 0 ≤ c i then g i+C else g i-C
  have hz : z ∈ box := by
    intro i _
    simp only [z,mem_Icc]
    split <;> constructor <;> linarith
  have eq (i) : c i * z i = c i * g i + C * |c i| := by
    unfold z
    split
    · rw [abs_of_nonneg ‹_›]; ring
    · rw [abs_of_neg (lt_of_not_ge ‹_›)]; ring
  have l := lo _ hz
  rw [← eval] at l
  simp_rw [eq,Finset.sum_add_distrib,← Finset.mul_sum] at l
  linarith

end ProjectiveMomentLifting.Coupling
