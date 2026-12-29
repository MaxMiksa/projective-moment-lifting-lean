import ProjectiveMomentLifting.MovingJoint

/-! Average the finite relations after inserting a distinguished packet.
Symmetry transfers the two weighted sums to the same index. The cost
and the centered test each contribute one error term. -/

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {Q : Submodule ℝ (F X)} {B M : ℝ}

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem transpose_average {k : ℕ} (w a : Fin k → ℝ)
    (b : Fin k → Fin k → ℝ) :
    (∑ i, w i*(a i + ∑ j, w j*b i j)) =
      ∑ i, w i*(a i + ∑ j, w j*b j i) := by
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem average_row {k : ℕ} (P : Fin k → Packet Q Y)
    (R : lawspace Q →ₗ[ℝ] Dual (F Y))
    (hb : 0 ≤ B) (hr : ∀ σ, ‖R σ‖ ≤ B*‖σ.val‖)
    (hm : ∀ j i, ‖R ((P j).input i)‖ ≤ M)
    (w : Fin k → ℝ) (K : Fin k → Fin k → ℝ) (F₀ : Fin k → F Y)
    (hw : ∀ i, 0 ≤ w i) (i : Fin k)
    (rep : ∑ j, (w j*K i j) • (P j).L = (P i).L)
    (test : ‖F₀ i‖ ≤ 1) :
    (P i).cost R + (P i).part R (hm i) (F₀ i) +
      (∑ j, w j*(|K i j| * (P j).cost R - K i j*(P j).part R (hm j) (F₀ i))) ≤
      B*(1 + ∑ j, w j*|K i j|) := by
  let A : Option (Fin k) → Packet Q Y := fun o => o.elim (P i) P
  let c : Option (Fin k) → ℝ := fun o => o.elim 1 (fun j => -(w j*K i j))
  have ha : ∀ o n, ‖R ((A o).input n)‖ ≤ M := by
    rintro (_ | j)
    · exact hm i
    · exact hm j
  have h := joint A R hb hr ha c Finset.univ 0 (F₀ i) test
  have e : (∑ j, c j • (A j).L) = 0 := by
    rw [Fintype.sum_option]
    simp only [A,c,Option.elim,one_smul,neg_smul,Finset.sum_neg_distrib,rep,add_neg_cancel]
  rw [e,map_zero,ContinuousLinearMap.zero_apply,zero_add,Submodule.coe_zero,sub_zero,
    norm_zero,zero_add,Fintype.sum_option,Fintype.sum_option] at h
  simp only [A,c,Option.elim,abs_one,one_mul,abs_neg,abs_mul,abs_of_nonneg (hw _)] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem average {k : ℕ} (P : Fin k → Packet Q Y)
    (R : lawspace Q →ₗ[ℝ] Dual (F Y))
    (hb : 0 ≤ B) (hr : ∀ σ, ‖R σ‖ ≤ B*‖σ.val‖)
    (hm : ∀ j i, ‖R ((P j).input i)‖ ≤ M) (w : Fin k → ℝ)
    (K : Fin k → Fin k → ℝ) (F₀ H : Fin k → F Y) {T ε D : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (sym : ∀ i j, K i j = K j i)
    (rep : ∀ i, ∑ j, (w j*K i j) • (P j).L = (P i).L)
    (cost : ∀ i, |(∑ j, w j*|K i j|) - (T-1)| ≤ ε)
    (test : ∀ i, ‖F₀ i‖ ≤ 1)
    (cent : ∀ i, ‖F₀ i - ∑ j, (w j*K i j) • F₀ j - H i‖ ≤ ε)
    (diag : ∀ i, D-ε ≤ T*(P i).cost R+(P i).part R (hm i) (H i)) :
    D ≤ B*T+(B+2*M+1)*ε := by
  let a (i : Fin k) := (P i).cost R + (P i).part R (hm i) (F₀ i)
  let b (i j : Fin k) := |K i j| * (P j).cost R - K i j*(P j).part R (hm j) (F₀ i)
  have upper (i : Fin k) : a i + ∑ j, w j*b i j ≤ B*(T+ε) := by
    apply (average_row P R hb hr hm w K F₀ hw i (rep i) (test i)).trans
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (cost i)).2]) hb
  have lower (i : Fin k) : D-ε-2*M*ε ≤ a i + ∑ j, w j*b j i := by
    let V := (P i).part R (hm i)
    let S := ∑ j, (w j*K i j) • F₀ j
    let Z := ∑ j, w j*|K i j|
    have hM := (norm_nonneg _).trans (hm i 0)
    have h₁ : |(Z-(T-1))*(P i).cost R| ≤ ε*M := by
      rw [abs_mul]
      exact mul_le_mul (cost i) (cost_abs (P i) R (hm i)) (abs_nonneg _)
        ((abs_nonneg _).trans (cost i))
    have h₂ : |V (F₀ i-S-H i)| ≤ M*ε := by
      rw [← Real.norm_eq_abs]
      exact (V.le_opNorm _).trans (mul_le_mul (part_norm (P i) R (hm i)) (cent i)
        (norm_nonneg _) hM)
    have e : (∑ j, w j*b j i) = Z*(P i).cost R - V S := by
      unfold Z S
      rw [Finset.sum_mul,map_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold b
      rw [sym j i,map_smul,smul_eq_mul]
      unfold V
      ring
    rw [e]
    have es (x y : F Y) : V (x-y) = V x - V y := map_sub V x y
    rw [es,es] at h₂
    have u : D-ε ≤ T*(P i).cost R + V (H i) := diag i
    change D-ε-2*M*ε ≤ (P i).cost R + V (F₀ i) + _
    linarith only [u,(abs_le.mp h₁).1,(abs_le.mp h₂).1]
  have bound : D-ε-2*M*ε ≤ B*(T+ε) := by
    calc
      _ = ∑ i, w i*(D-ε-2*M*ε) := by rw [← Finset.sum_mul,hw',one_mul]
      _ ≤ ∑ i, w i*(a i + ∑ j, w j*b j i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) (hw i)
      _ = ∑ i, w i*(a i + ∑ j, w j*b i j) := (transpose_average w a b).symm
      _ ≤ ∑ i, w i*(B*(T+ε)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hw i)
      _ = _ := by rw [← Finset.sum_mul,hw',one_mul]
  linarith

end ProjectiveMomentLifting.Moving
