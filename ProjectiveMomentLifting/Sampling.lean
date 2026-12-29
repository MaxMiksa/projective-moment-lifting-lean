import ProjectiveMomentLifting.Empirical

/-! Deterministic signed sampling in a real inner product space. -/
noncomputable section
namespace ProjectiveMomentLifting.Sampling
open Rates Real
open scoped RealInnerProductSpace

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : X → E} {h : X → ℝ} {N : ℕ} {A : ℝ}

/-- A violated constraint chooses a signed unit step. Every vector fitting
that constraint pays strictly more than the increment of the potential. -/
private theorem step (hp : ∀ x, ‖P x‖ = 1) {b : ℝ}
    (bad : ∀ w : E, ∃ x, A + b < |h x - ⟪w,P x⟫|) (z : E) :
    ∃ (x : X) (u : E), ∀ w : E, |h x - ⟪w,P x⟫| ≤ A →
      b/2 * (‖u‖^2 - ‖z‖^2 + 1) < ⟪w,u⟫ - ⟪w,z⟫ := by
  obtain ⟨x,hx⟩ := bad (b • z)
  rw [real_inner_smul_left] at hx
  rcases lt_abs.mp hx with hpos | hneg
  · refine ⟨x,z+P x,?_⟩
    intro w hw
    rw [norm_add_sq_real,hp,inner_add_right]
    linarith [(abs_le.mp hw).2]
  · refine ⟨x,z-P x,?_⟩
    intro w hw
    rw [norm_sub_sq_real,hp,inner_sub_right]
    linarith [(abs_le.mp hw).1]

private theorem obstruction (hp : ∀ x, ‖P x‖ = 1) {b : ℝ}
    (bad : ∀ w : E, ∃ x, A + b < |h x - ⟪w,P x⟫|) (k : ℕ) :
    ∃ (l : List (X × X)) (z : E), l.length = k ∧
      ∀ w : E, (∀ t ∈ l, |h t.1 - ⟪w,P t.1⟫| ≤ A ∧ |h t.2 - ⟪w,P t.2⟫| ≤ A) →
        b/2 * (‖z‖^2 + 2*k) ≤ ⟪w,z⟫ ∧ (0 < k → b/2 * (‖z‖^2 + 2*k) < ⟪w,z⟫) := by
  induction k with
  | zero => exact ⟨[],0,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨l,z,hl,hz⟩ := ih
    obtain ⟨x,u,hu⟩ := step hp bad z
    obtain ⟨y,v,hv⟩ := step hp bad u
    refine ⟨(x,y)::l,v,by simp [hl],?_⟩
    intro w hw
    have h₀ := (hz w (fun t ht => hw t (List.mem_cons_of_mem _ ht))).1
    obtain ⟨hx,hy⟩ := hw (x,y) (by simp)
    have h₁ := hu w hx
    have h₂ := hv w hy
    rw [Nat.cast_succ]
    constructor
    · linarith
    · intro _
      linarith

/-- A norm bound for fits on all samples of size twice N implies a uniform
fit. The sample may depend on all preceding violations. -/
theorem global_fit (hp : ∀ x, ‖P x‖ = 1) (hn : 0 < N) (fit : Empirical.Fits P h N A) :
    ∃ w : E, ∀ x, |h x - ⟪w,P x⟫| ≤ A + empirical N := by
  by_contra! bad
  let b := empirical N
  obtain ⟨l,z,hl,hz⟩ := obstruction hp bad N
  obtain ⟨w,hw,hf⟩ := fit l hl
  have hlt := (hz w hf).2 hn
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  have hlog := log_nonneg (show (1:ℝ) ≤ 2*N by linarith)
  have hb : 0 ≤ b := by unfold b empirical; positivity
  have heq : b^2 * (2*N) = 2*153^2*(1+log (2*(N:ℝ))) := by
    unfold b empirical
    rw [mul_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  have hw' : ‖w‖ ≤ b*√(2*(N:ℝ)) := by
    rw [← heq,← sq_sqrt (show (0:ℝ) ≤ 2*N by positivity),← mul_pow] at hw
    exact le_of_sq_le_sq hw (by positivity)
  have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm w z)
  have h₂ := mul_le_mul_of_nonneg_right hw' (norm_nonneg z)
  have h₃ := sq_nonneg (√(2*(N:ℝ)) - ‖z‖)
  rw [sub_sq,sq_sqrt (by positivity)] at h₃
  change b/2 * (‖z‖^2 + 2*N) < _ at hlt
  linarith [mul_nonneg hb h₃]

end ProjectiveMomentLifting.Sampling
