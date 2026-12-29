import ProjectiveMomentLifting.AxisPolyCore

noncomputable section
namespace ProjectiveMomentLifting.AxisPoly
open Cyclic MeasureTheory Set
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

/-! A triangular generation argument that also works in an arbitrary
submodule containing the required initial segment of even modes. -/

private theorem solve_mem (S : Submodule ℝ (ℝ → ℝ)) (f g h : ℝ → ℝ)
    {a b c : ℝ} (ha : 0 < a) (hg : g ∈ S) (hh : h ∈ S)
    (e : ∀ t, a*f t = b*g t + c*h t) : f ∈ S := by
  have u : f = a⁻¹ • (b • g + c • h) := by
    funext t
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,← e,inv_mul_cancel_left₀ ha.ne']
  rw [u]
  exact S.smul_mem _ (S.add_mem (S.smul_mem _ hg) (S.smul_mem _ hh))

theorem powers (S : Submodule ℝ (ℝ → ℝ)) (i k : ℕ)
    (hs : ∀ j ≤ k+i, P j ∈ S) :
    (fun t : ℝ => t^i*P k t) ∈ S := by
  induction i generalizing k with
  | zero => simpa only [pow_zero,one_mul] using hs k (by omega)
  | succ i ih =>
    have odd (m : ℕ) (hm : m ≤ k) :
        (fun t : ℝ => t^(i+1)*A (2*m+1) t) ∈ S := by
      have l := ih m (fun j hj => hs j (by omega))
      have u := ih (m+1) (fun j hj => hs j (by omega))
      apply solve_mem S _ _ _ (a := 2*((2*m:ℕ):ℝ)+3)
        (b := ((2*m:ℕ):ℝ)+2) (c := ((2*m:ℕ):ℝ)+1) (by positivity) u l
      intro t
      have e := A_step (2*m) t
      rw [if_pos (by omega : 2*m%2 = 0)] at e
      unfold P
      rw [show 2*(m+1) = 2*m+2 by omega,pow_succ]
      linear_combination -(t^i)*e
    cases k with
    | zero =>
      have h := odd 0 le_rfl
      simpa only [P_zero,Nat.mul_zero,Nat.zero_add,A_one] using h
    | succ k =>
      have l := odd k (by omega)
      have u := odd (k+1) le_rfl
      apply solve_mem S _ _ _ (a := 2*((2*k+1:ℕ):ℝ)+3)
        (b := ((2*k+1:ℕ):ℝ)+2) (c := ((2*k+1:ℕ):ℝ)+1) (by positivity) u l
      intro t
      have e := A_step (2*k+1) t
      rw [if_neg (by omega : (2*k+1)%2 ≠ 0)] at e
      unfold P
      rw [show 2*(k+1) = 2*k+1+1 by omega]
      linear_combination -(t^(i+1))*e

theorem power_of_initial (S : Submodule ℝ (ℝ → ℝ)) (i : ℕ)
    (hs : ∀ j ≤ i, P j ∈ S) :
    (fun t : ℝ => t^i) ∈ S := by
  simpa only [P_zero,mul_one] using powers S i 0 (fun j hj => hs j (by omega))

theorem power_mem (k : ℕ) :
    (fun r : ℝ => r^k) ∈ Submodule.span ℝ (Set.range P) :=
  power_of_initial _ k (fun j _ => Submodule.subset_span (Set.mem_range_self j))

end ProjectiveMomentLifting.AxisPoly
