import ProjectiveMomentLifting.Beta

noncomputable section
namespace ProjectiveMomentLifting.Signal
open MeasureTheory Set
set_option maxHeartbeats 1200000

/-! A decreasing ramp and its reflection give a continuous test.
Pairwise sums are nonnegative. At least one entry is beyond the
ramp, which saves one unit in the upper bound. -/

def ramp (a b t : ℝ) := min 1 (max 0 ((b-t)/(b-a)))
def wave (a b t : ℝ) := ramp a b t - ramp a b (1-t)

structure Shape (d : ℕ) (ψ : ℝ → ℝ) : Prop where
  continuous : Continuous ψ
  zero : ψ 0 = 1
  one : ψ 1 = -1
  flip : ∀ t ∈ Icc (0:ℝ) 1, ψ (1-t) = -ψ t
  bounds : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x) → l.sum = 1 →
    (l.length = 3 ∨ d = 4 ∧ l.length = 4) →
    0 ≤ (l.map ψ).sum ∧ (l.map ψ).sum ≤ (l.length:ℝ)-1

theorem ramp_le (a b t : ℝ) : ramp a b t ≤ 1 := min_le_left _ _
theorem ramp_nn (a b t : ℝ) : 0 ≤ ramp a b t := le_min zero_le_one (le_max_left _ _)

variable {a b : ℝ}

theorem ramp_full (h : a < b) {t : ℝ} (ht : t ≤ a) : ramp a b t = 1 := by
  unfold ramp
  exact min_eq_left (le_max_of_le_right ((le_div_iff₀ (sub_pos.mpr h)).2 (by linarith)))

theorem ramp_zero (h : a < b) {t : ℝ} (ht : b ≤ t) : ramp a b t = 0 := by
  unfold ramp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    min_eq_right zero_le_one]

theorem ramp_anti (h : a < b) : Antitone (ramp a b) := by
  intro x y hxy
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (by linarith) (by linarith)))

theorem wave_flip (a b t : ℝ) : wave a b (1-t) = -wave a b t := by
  unfold wave
  rw [sub_sub_cancel,neg_sub]

theorem wave_cont (h : a < b) : Continuous (wave a b) := by
  have e := (sub_pos.mpr h).ne'
  unfold wave ramp
  fun_prop

theorem wave_le (a b t : ℝ) : wave a b t ≤ 1 :=
  (sub_le_self _ (ramp_nn _ _ _)).trans (ramp_le _ _ _)

theorem wave_pair (h : a < b) {x y : ℝ} (hs : x+y ≤ 1) :
    0 ≤ wave a b x + wave a b y := by
  unfold wave
  linarith [ramp_anti h (show x ≤ 1-y by linarith),ramp_anti h (show y ≤ 1-x by linarith)]

theorem wave_nonpos (h : a < b) {x : ℝ} (hx : b ≤ x) : wave a b x ≤ 0 := by
  rw [wave,ramp_zero h hx]
  exact sub_nonpos.mpr (ramp_nn _ _ _)

theorem triple (h : a < b) (hb : b ≤ 1/4) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (e : x+y+z = 1) :
    0 ≤ wave a b x + wave a b y + wave a b z ∧
    wave a b x + wave a b y + wave a b z ≤ 2 := by
  constructor
  · linarith [wave_pair h (show x+y ≤ 1 by linarith),wave_pair h (show y+z ≤ 1 by linarith),
      wave_pair h (show z+x ≤ 1 by linarith)]
  · have u : b ≤ x ∨ b ≤ y ∨ b ≤ z := by by_contra! k; linarith
    rcases u with u|u|u <;>
      linarith [wave_nonpos h u,wave_le a b x,wave_le a b y,wave_le a b z]

theorem quad (h : a < b) (hb : b ≤ 1/4) {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (e : x+y+z+w = 1) :
    0 ≤ wave a b x + wave a b y + wave a b z + wave a b w ∧
    wave a b x + wave a b y + wave a b z + wave a b w ≤ 3 := by
  constructor
  · linarith [wave_pair h (show x+y ≤ 1 by linarith),wave_pair h (show z+w ≤ 1 by linarith)]
  · have u : b ≤ x ∨ b ≤ y ∨ b ≤ z ∨ b ≤ w := by by_contra! k; linarith
    rcases u with u|u|u|u <;>
      linarith [wave_nonpos h u,wave_le a b x,wave_le a b y,wave_le a b z,wave_le a b w]

theorem shape (d : ℕ) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1/4) :
    Shape d (wave a b) where
  continuous := wave_cont h
  zero := by rw [wave,ramp_full h ha,ramp_zero h (by linarith),sub_zero]
  one := by rw [wave,ramp_zero h (by linarith),sub_self,ramp_full h ha,zero_sub]
  flip := fun t _ => wave_flip a b t
  bounds := by
    intro l hp he hl
    rcases l with _|⟨x,_|⟨y,_|⟨z,_|⟨w,_|⟨v,l⟩⟩⟩⟩⟩ <;> simp at hl
    · simp [← add_assoc] at hp he ⊢
      norm_num
      exact triple h hb hp.1 hp.2.1 hp.2.2 he
    · simp [← add_assoc] at hp he ⊢
      norm_num
      exact quad h hb hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 he

end ProjectiveMomentLifting.Signal
