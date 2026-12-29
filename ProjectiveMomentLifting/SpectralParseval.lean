import ProjectiveMomentLifting.SpectralBessel

/-! Variational Parseval identities for the diagonal and perpendicular pairings. -/
noncomputable section
open Real Set MeasureTheory
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1200000

/-- If a positive quadratic form is diagonal on the modes and bounded by
twice the ambient norm squared, density upgrades Bessel's bound to equality.
The same individual variational energies work for all such forms. -/
theorem weightedParseval {P Q R : Form} (f : Func)
    (hp : ∀ a b, P a b = P b a) (hq : ∀ a b, Q a b = Q b a)
    (hn : ∀ a, 0 ≤ P a a) (hr : ∀ a b, R a b = R b a)
    (hb : ∀ v, 0 ≤ R v v ∧ R v v ≤ 2*P v v)
    (r : ℕ → ℝ) (hr' : ∀ i, 0 ≤ r i)
    (he : ∀ i, ∀ v ∈ mode P Q f i, ∀ h, R h v = r i * P h v)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ g ∈ modeSpan P Q f n,
      P (f-g) (f-g) ≤ ε) :
    HasSum (fun n => r n * modalEnergy P Q f n) (R f f) := by
  apply hasSum_of_isLUB_of_nonneg _ (fun i => mul_nonneg (hr' i) (energyNonneg hp hn Q f i))
  constructor
  · rintro _ ⟨s,rfl⟩
    apply supremumSum hr' s
    intro u hu
    have h := (hb (f - ∑ i ∈ s, u i)).1
    rw [residualEnergy hp hq hr he hu] at h
    exact sub_nonneg.mp h
  · intro B hB
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n,g,hg,hg'⟩ := hd (ε/2) (half_pos hε)
    obtain ⟨u,hu,rfl⟩ := hg
    have h := (hb (f - ∑ i ∈ Finset.range n, u i)).2
    rw [residualEnergy hp hq hr he hu] at h
    have k : (∑ i ∈ Finset.range n, r i * (2 * P f (u i) - P (u i) (u i))) ≤ B := by
      refine le_trans ?_ (hB (mem_range_self (Finset.range n)))
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (leEnergy hp hn (hu i)) (hr' i)
    linarith

theorem pairDiagonalBound {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (g : Func) :
    0 ≤ (pairing a a + pairing a b) g g ∧
    (pairing a a + pairing a b) g g ≤ 2*pairing a a g g := by
  let u (U : Rot) := g (U.val a)
  let v (U : Rot) := g (U.val b)
  have cu : Continuous u := g.continuous.comp (eval_cont a)
  have cv : Continuous v := g.continuous.comp (eval_cont b)
  have d : (∫ U, v U*v U ∂uniform Rot) = ∫ U, u U*u U ∂uniform Rot := by
    change pairing b b g g = pairing a a g g
    rw [diagEval,diagEval,independent (𝕜 := ℝ) (ha.trans hb.symm)]
  have h (c : ℝ) (hc : c = 2 ∨ c = -2) :
      0 ≤ (∫ U, u U*u U ∂uniform Rot) + (∫ U, v U*v U ∂uniform Rot) +
      c * (∫ U, u U*v U ∂uniform Rot) := by
    rw [← integral_add (compactInt (cu.mul cu)) (compactInt (cv.mul cv)),
      ← integral_const_mul, ← integral_add
      (compactInt ((cu.mul cu).add (cv.mul cv)))
      (compactInt (continuous_const.mul (cu.mul cv)))]
    apply integral_nonneg
    intro U
    change 0 ≤ u U*u U + v U*v U + c*(u U*v U)
    rcases hc with rfl|rfl <;> nlinarith [sq_nonneg (u U + v U),sq_nonneg (u U - v U)]
  have hp := h 2 (Or.inl rfl)
  have hn := h (-2) (Or.inr rfl)
  rw [d] at hp hn
  change 0 ≤ (∫ U, u U*u U ∂uniform Rot) + (∫ U, u U*v U ∂uniform Rot) ∧
    (∫ U, u U*u U ∂uniform Rot) + (∫ U, u U*v U ∂uniform Rot) ≤
    2*(∫ U, u U*u U ∂uniform Rot)
  constructor <;> linarith

theorem modalSums {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ho : @inner ℝ Space _ a b = 0) (f : Func)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ g ∈ modeSpan (pairing a a) (pairing a b) f n,
      pairing a a (f-g) (f-g) ≤ ε) :
    let m := modalEnergy (pairing a a) (pairing a b) f
    HasSum m (pairing a a f f) ∧
    HasSum (fun n => 3*(1+2*legendre n)*m n) (3*pairing a a f f + 6*pairing a b f f) := by
  let P := pairing a a
  let Q := pairing a b
  let m := modalEnergy P Q f
  have hp := diagSymm a
  have hq := pairingSymm ha hb ho
  have hn := diagPos a
  have p : HasSum m (P f f) := by
    have z := weightedParseval f hp hq hn hp
      (fun v => ⟨hn v,by linarith [hn v]⟩) (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ _ _ => (one_mul _).symm) hd
    simp only [one_mul] at z
    exact z
  have hr : ∀ u v, (P+Q) u v = (P+Q) v u := by
    intro u v
    simp only [LinearMap.add_apply]
    exact congrArg₂ (· + ·) (hp u v) (hq u v)
  have hc (i : ℕ) : 0 ≤ 1 + legendre i := by
    by_cases e : 3 ≤ i
    · linarith [(abs_le.mp (legendre_decay i e)).1]
    have hi : i ≤ 2 := by omega
    interval_cases i <;> norm_num [legendre,Nat.centralBinom,Nat.choose]
  have q : HasSum (fun n => (1+legendre n)*m n) (P f f + Q f f) := by
    apply weightedParseval f hp hq hn hr (pairDiagonalBound ha hb) _ hc _ hd
    intro i v hv h
    simp only [LinearMap.add_apply,add_mul,one_mul]
    exact congrArg (P h v + ·) (hv.1.1 h)
  refine ⟨p,?_⟩
  change HasSum (fun n => 3*(1+2*legendre n)*m n) (3*P f f + 6*Q f f)
  convert (q.mul_left 6).sub (p.mul_left 3) using 1
  · funext n
    ring
  · ring

end ProjectiveMomentLifting.JointBound
