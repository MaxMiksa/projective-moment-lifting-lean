import ProjectiveMomentLifting.CyclicRotateEvaluation
import ProjectiveMomentLifting.CyclicModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-! Exact samples of the first and second circular frequencies. -/
noncomputable section
open Real
namespace ProjectiveMomentLifting.Cyclic
namespace Rotation
set_option maxHeartbeats 1200000

def phase (i : Fin 12) : ℝ := i.val * (π/6)

theorem wave_one (i : Fin 12) : value (wave i.val) = cosOne i := by
  fin_cases i <;> norm_num [wave, value, cosOne]

theorem wave_two (i : Fin 12) : value (wave (2*i.val)) = cosTwo i := by
  fin_cases i <;> norm_num [wave, value, cosTwo]

theorem advance (i : Fin 11) :
    cosOne i.succ = cosOne i.castSucc * (√3 / 2) - sinOne i.castSucc * (1/2) ∧
    sinOne i.succ = sinOne i.castSucc * (√3 / 2) + cosOne i.castSucc * (1/2) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases i <;> constructor <;> norm_num [cosOne, sinOne] <;>
    first | linarith only [h] | change (1:ℝ) = _; linarith only [h] | change √3 = _; ring

theorem samples (i : Fin 12) :
    cosOne i = 2 * cos (phase i) ∧ sinOne i = 2 * sin (phase i) := by
  suffices ∀ n : ℕ, ∀ hn : n < 12, cosOne ⟨n,hn⟩ = 2 * cos (n * (π/6)) ∧
      sinOne ⟨n,hn⟩ = 2 * sin (n * (π/6)) from this i.val i.isLt
  intro n
  induction n with
  | zero => intro h; norm_num [cosOne, sinOne]
  | succ n ih =>
    intro hn
    let j : Fin 11 := ⟨n,by omega⟩
    have prev : cosOne j.castSucc = 2*cos (n * (π/6)) ∧
        sinOne j.castSucc = 2*sin (n * (π/6)) := ih (by omega)
    change cosOne j.succ = _ ∧ sinOne j.succ = _
    rw [(advance j).1, (advance j).2, prev.1, prev.2, Nat.cast_succ, add_mul,
      one_mul, cos_add, sin_add, cos_pi_div_six, sin_pi_div_six]
    constructor <;> ring

theorem twice (i : Fin 12) :
    cosTwo i = cosOne i ^ 2 - 2 ∧ sinTwo i = cosOne i * sinOne i := by
  fin_cases i <;> norm_num [cosTwo, sinTwo, cosOne, sinOne]

theorem double_samples (i : Fin 12) :
    cosTwo i = 2 * cos (2 * phase i) ∧ sinTwo i = 2 * sin (2 * phase i) := by
  rw [(twice i).1, (twice i).2, (samples i).1, (samples i).2, cos_two_mul, sin_two_mul]
  constructor <;> ring

end Rotation

end ProjectiveMomentLifting.Cyclic
