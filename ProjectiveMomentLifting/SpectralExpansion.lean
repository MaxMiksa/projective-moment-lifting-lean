import ProjectiveMomentLifting.SpectralPolynomial

noncomputable section
open Real MeasureTheory
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1200000

/-- The mode of degree twice the index. In the three lowest modes we only
retain vectors orthogonal to the given test. -/
def mode (P Q : Form) (f : Func) (n : ℕ) : Submodule ℝ Func where
  carrier := {g | g ∈ Eigenspace P Q f n ∧ (n < 3 → P f g = 0)}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨Submodule.add_mem _ hu hv,fun e => by rw [map_add,hu' e,hv' e,zero_add]⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨Submodule.smul_mem _ c hu,fun e => by rw [map_smul,hu' e,smul_zero]⟩

def modeSpan (P Q : Form) (f : Func) (n : ℕ) : Submodule ℝ Func where
  carrier := {g | ∃ u : ℕ → Func, (∀ i, u i ∈ mode P Q f i) ∧
    (∑ i ∈ Finset.range n, u i) = g}
  zero_mem' := ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro g h ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨fun i => u i + v i,fun i => Submodule.add_mem _ (hu i) (hv i),
      Finset.sum_add_distrib⟩
  smul_mem' := by
    rintro c g ⟨u,hu,rfl⟩
    exact ⟨fun i => c • u i,fun i => Submodule.smul_mem _ _ (hu i),
      Finset.smul_sum.symm⟩

variable {P Q : Form} {f g : Func} {n : ℕ}

theorem modeSpanStep (hu : g ∈ modeSpan P Q f n) {v : Func}
    (hv : v ∈ mode P Q f n) : g+v ∈ modeSpan P Q f (n+1) := by
  obtain ⟨u,hu,rfl⟩ := hu
  refine ⟨fun i => if i = n then v else u i,?_,?_⟩
  · intro i
    dsimp only
    split
    next e => subst i; exact hv
    next => exact hu i
  · rw [Finset.sum_range_succ,if_pos rfl]
    exact congrArg (· + v) (Finset.sum_congr rfl (fun i hi =>
      if_neg (Finset.mem_range.mp hi).ne))

theorem modeSpanMono (P Q : Form) (f : Func) : Monotone (modeSpan P Q f) := by
  apply monotone_nat_of_le_succ
  intro n g hg
  simpa using modeSpanStep hg (Submodule.zero_mem _)

theorem expandFromLower (hg : n < 3 → P f g = 0)
    {l : Func} (hl : l ∈ modeSpan P Q f n)
    (e : ∀ h, Q h g = P h l + legendre n * P h g) :
    g ∈ modeSpan P Q f (n+1) := by
  obtain ⟨u,hu,rfl⟩ := hl
  let v (i : ℕ) := (legendre i - legendre n)⁻¹ • u i
  let w := ∑ i ∈ Finset.range n, v i
  have hv (i) : v i ∈ mode P Q f i := Submodule.smul_mem _ _ (hu i)
  have hw : w ∈ modeSpan P Q f n := ⟨v,hv,rfl⟩
  have r (h : Func) : Q h w - legendre n * P h w = P h (∑ i ∈ Finset.range n, u i) := by
    unfold w
    rw [map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have ne := sub_ne_zero.mpr (distinctLegendre (Finset.mem_range.mp hi))
    rw [(hv i).1.1 h,← sub_mul]
    unfold v
    rw [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  have h : g-w ∈ mode P Q f n := by
    have a (hn : n < 3) : P f (g-w) = 0 := by
      rw [map_sub,hg hn]
      unfold w
      rw [map_sum,Finset.sum_eq_zero (fun i hi => (hv i).2 (by
        have := Finset.mem_range.mp hi; omega)),sub_zero]
    exact ⟨⟨fun h => by rw [map_sub,map_sub,e]; linarith only [r h],
      fun hn => a (by omega)⟩,a⟩
  simpa only [add_sub_cancel] using modeSpanStep hw h

variable {a b x : Space} {F : ℝ × ℝ → ℝ}

theorem zonalExpansion (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (hx : ‖x‖ = 1) (h : Test F)
    (h4 : pairing a a (sphereTest h) (zonal x 2) = 0) (n : ℕ) :
    zonal x n ∈ modeSpan (pairing a a) (pairing a b) (sphereTest h) (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hl : lowerPart x n ∈ modeSpan (pairing a a) (pairing a b) (sphereTest h) n := by
      apply Submodule.sum_mem
      intro i hi
      have lt := Finset.mem_range.mp hi
      exact Submodule.smul_mem _ _ (modeSpanMono _ _ _ (show i+1 ≤ n from lt) (ih i lt))
    apply expandFromLower _ (Submodule.smul_mem _ ((-1:ℝ)^n * legendre n) hl)
    · intro g
      have id : ((-1:ℝ)^n * legendre n)*(-1)^n = legendre n := by
        rw [mul_right_comm,← mul_pow]; norm_num
      rw [zonalAction ha hb ho hx,complementExpand,map_add,map_smul,map_smul,
        smul_eq_mul,smul_eq_mul,mul_add,← mul_assoc _ ((-1:ℝ)^n) _,id]
    · intro hn
      interval_cases n
      · exact constantOrth ha h _
      · exact linearOrth ha h _
      · exact h4

theorem finiteExpansion (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (h : Test F)
    (h4 : ∀ x, ‖x‖ = 1 → pairing a a (sphereTest h) (zonal x 2) = 0)
    (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Space) (n : Fin m → ℕ)
    (hx : ∀ i, ‖x i‖ = 1) :
    finiteZonal m c x n ∈ modeSpan (pairing a a) (pairing a b) (sphereTest h)
      (Finset.univ.sup n + 1) := by
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (modeSpanMono _ _ _
    (Nat.add_le_add_right (Finset.le_sup (f := n) hi) 1)
    (zonalExpansion ha hb ho (hx i) h (h4 _ (hx i)) _))

end ProjectiveMomentLifting.JointBound
