import ProjectiveMomentLifting.SpectralZonal

noncomputable section
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1200000

theorem errorControl {P Q : Form} {f g : Func} {n : ℕ}
    (hp : ∀ a b, P a b = P b a) (hq : ∀ a b, Q a b = Q b a)
    (hn : ∀ a, 0 ≤ P a a) (hg : g ∈ tower P Q f n) :
    0 ≤ Q g g + 5/16*P g g + P (f-g) (f-g) := by
  obtain ⟨l,_,hl,he,hb⟩ := towerBound hp hq hn hg
  have k := hn ((f-g)+l)
  simp only [map_add,LinearMap.add_apply,hp l (f-g)] at k
  have e : P (f-g) l = -P l l := by rw [map_sub,LinearMap.sub_apply,hl,he,zero_sub]
  linarith

def finiteZonal (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Space) (n : Fin m → ℕ) : Func :=
  ∑ i, c i • zonal (x i) (n i)

theorem finiteZonal_apply (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Space) (n : Fin m → ℕ)
    (y : Space) : finiteZonal m c x n y = ∑ i, c i * Haar.height ℝ (x i) y ^ (n i) := by
  simp [finiteZonal,ContinuousMap.sum_apply,zonal,power]

theorem finiteZonal_mem {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) {F : ℝ × ℝ → ℝ} (h : Test F)
    (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Space) (n : Fin m → ℕ)
    (hx : ∀ i, ‖x i‖ = 1) :
    finiteZonal m c x n ∈ tower (pairing a a) (pairing a b) (sphereTest h)
      (Finset.univ.sup n + 1) := by
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (towerMono _ _ _
    (Nat.add_le_add_right (Finset.le_sup (f := n) hi) 1) (zonalTower ha hb ho (hx i) h _))

theorem polynomialBound {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) {F : ℝ × ℝ → ℝ} (h : Test F)
    (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Space) (n : Fin m → ℕ)
    (hx : ∀ i, ‖x i‖ = 1) :
    let g := fun y => ∑ i, c i * Haar.height ℝ (x i) y ^ (n i)
    let e := fun y => evalTest F y - g y
    0 ≤ pair a b g g + 5/16 * pair a a g g + pair a a e e := by
  have e := errorControl (diagSymm a) (pairingSymm ha hb ho) (diagPos a)
    (finiteZonal_mem ha hb ho h m c x n hx)
  let g := finiteZonal m c x n
  have eq : (fun y => ∑ i, c i * Haar.height ℝ (x i) y ^ (n i)) = ⇑g :=
    funext fun y => (finiteZonal_apply m c x n y).symm
  rw [eq]
  exact e

end ProjectiveMomentLifting.JointBound
