import ProjectiveMomentLifting.MovingCharge
import ProjectiveMomentLifting.SignalShape

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Signal

def adjust (r t : ℝ) : ℝ := if t = 1 then -r else if t = 0 then r else 0

def spikeVal (d : ℕ) (ψ : ℝ → ℝ) (u a T r t : ℝ) :=
  toll d t + (a*(ψ t-u) - adjust r t)/T

set_option maxHeartbeats 1800000

private theorem two_three {ψ : ℝ → ℝ} (h : Shape 3 ψ) (u T v w : ℝ)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : v+w = 1) :
    let f := spikeVal 3 ψ u (-1) T (-1*(1-3*u))
    |f 0 + f v + f w| ≤ 1 := by
  dsimp only
  by_cases h₀ : v = 0
  · rw [h₀,show w = 1 by linarith]
    norm_num [spikeVal,toll,threshold,adjust,h.zero,h.one]; ring_nf; norm_num
  by_cases h₁ : w = 0
  · rw [h₁,show v = 1 by linarith]
    norm_num [spikeVal,toll,threshold,adjust,h.zero,h.one]; ring_nf; norm_num
  have e : ψ w = -ψ v := by
    rw [show w = 1-v by linarith,h.flip v ⟨hv,by linarith⟩]
  have a : v ≠ 1 := by intro hv; apply h₁; linarith
  have b : w ≠ 1 := by intro hw; apply h₀; linarith
  norm_num [spikeVal,toll,adjust,h.zero,e,h₀,h₁,a,b]; ring_nf; norm_num

private theorem two_four {ψ : ℝ → ℝ} (h : Shape 4 ψ) (u T v w : ℝ)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : v+w = 1) :
    let f := spikeVal 4 ψ u (2/3) T (2/3*(1-2*u))
    |f 0 + f 0 + f v + f w| ≤ 1 := by
  dsimp only
  by_cases h₀ : v = 0
  · rw [h₀,show w = 1 by linarith]
    norm_num [spikeVal,toll,threshold,adjust,h.zero,h.one]; ring_nf; norm_num
  by_cases h₁ : w = 0
  · rw [h₁,show v = 1 by linarith]
    norm_num [spikeVal,toll,threshold,adjust,h.zero,h.one]; ring_nf; norm_num
  have e : ψ w = -ψ v := by
    rw [show w = 1-v by linarith,h.flip v ⟨hv,by linarith⟩]
  have a : v ≠ 1 := by intro hv; apply h₁; linarith
  have b : w ≠ 1 := by intro hw; apply h₀; linarith
  norm_num [spikeVal,toll,adjust,h.zero,e,h₀,h₁,a,b]; ring_nf; norm_num

private theorem three_four {ψ : ℝ → ℝ} (h : Shape 4 ψ) {u T : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1/2) (ht : 0 < T) (hT : 4 ≤ 1.5*T)
    (v w z : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) (hs : v+w+z = 1) :
    let f := spikeVal 4 ψ u (2/3) T (2/3*(1-2*u))
    |f 0 + f v + f w + f z| ≤ 1 := by
  dsimp only
  by_cases h₀ : v = 0
  · rw [h₀]
    exact two_four h u T w z hw hz (by linarith)
  by_cases h₁ : w = 0
  · rw [h₁,add_right_comm _ _ (spikeVal _ _ _ _ _ _ 0)]
    exact two_four h u T v z hv hz (by linarith)
  by_cases h₂ : z = 0
  · rw [h₂,add_right_comm _ _ (spikeVal _ _ _ _ _ _ 0),
      add_right_comm _ _ (spikeVal _ _ _ _ _ _ 0)]
    exact two_four h u T v w hv hw (by linarith)
  have a : v ≠ 1 := by intro he; apply h₁; linarith
  have b : w ≠ 1 := by intro he; apply h₀; linarith
  have c : z ≠ 1 := by intro he; apply h₀; linarith
  have e := h.bounds [v,w,z] (by simp [hv,hw,hz]) (by simpa [add_assoc] using hs)
    (Or.inl rfl)
  norm_num at e
  rw [abs_le]
  norm_num [spikeVal,toll,adjust,h.zero,a,b,c,h₀,h₁,h₂]
  have lo : -(1/2) ≤ (2/3*(ψ v + ψ w + ψ z - 2*u))/T := by
    rw [le_div_iff₀ ht]
    linarith
  have hi : (2/3*(ψ v + ψ w + ψ z - 2*u))/T ≤ 1/2 := by
    rw [div_le_iff₀ ht]
    linarith
  ring_nf at lo hi ⊢
  constructor <;> linarith only [lo,hi]

theorem spike_bound {d : ℕ} {ψ : ℝ → ℝ} {u a T r : ℝ}
    (h : Signal.Shape d ψ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) (ht : 0 < T)
    (ha : (d = 3 ∧ a = -1 ∧ r = a*(1-3*u)) ∨
      (d = 4 ∧ a = 2/3 ∧ r = a*(1-2*u) ∧ 4 ≤ 1.5*T))
    (x : Fin d → ℝ) (hp : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hz : ∃ i, x i = 0) : |∑ i, spikeVal d ψ u a T r (x i)| ≤ 1 := by
  obtain ⟨i,hi⟩ := hz
  rcases ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,hT⟩
  · let e := Equiv.swap (0 : Fin 3) i
    rw [← Equiv.sum_comp e] at hs ⊢
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      show e 0 = i by simp [e],hi,zero_add,← add_assoc] at hs ⊢
    exact two_three h u T _ _ (hp _) (hp _) hs
  · let e := Equiv.swap (0 : Fin 4) i
    rw [← Equiv.sum_comp e] at hs ⊢
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      show e 0 = i by simp [e],hi,zero_add,← add_assoc] at hs ⊢
    exact three_four h hu hu' ht hT _ _ _ (hp _) (hp _) (hp _) hs

theorem signal_bound {d : ℕ} {ψ : ℝ → ℝ} {u a T r : ℝ}
    (h : Signal.Shape d ψ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) (ht : 0 < T)
    (ha : (d = 3 ∧ a = -1 ∧ r = a*(1-3*u)) ∨
      (d = 4 ∧ a = 2/3 ∧ r = a*(1-2*u) ∧ 4 ≤ 1.5*T))
    (x : Fin d → ℝ) (hp : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    |a*((∑ i, ψ (x i))-((d:ℝ)-1)/2)| ≤ 1 := by
  have _ := And.intro hu (And.intro hu' ht)
  have b := h.bounds (List.ofFn x) (by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact hp i) (by simpa [Fin.sum_ofFn] using hs) (by
      rw [List.length_ofFn]
      rcases ha with h|h <;> simp [h.1])
  rw [List.map_ofFn,Fin.sum_ofFn,List.length_ofFn] at b
  rw [abs_le]
  rcases ha with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> norm_num at b ⊢ <;>
    constructor <;> linarith

end ProjectiveMomentLifting.Moving
