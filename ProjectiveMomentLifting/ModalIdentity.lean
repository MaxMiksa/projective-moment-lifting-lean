import ProjectiveMomentLifting.RealCeiling
import ProjectiveMomentLifting.SpectralParseval
import ProjectiveMomentLifting.ModalLow

noncomputable section
namespace ProjectiveMomentLifting.JointBound
open Haar Real RealIntegral MeasureTheory
set_option maxHeartbeats 1000000
variable {a b : Space} {F : ℝ × ℝ → ℝ}

theorem modalDense (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : @inner ℝ Space _ a b = 0)
    (h : Test F) (h4 : ∀ x, ‖x‖ = 1 → pairing a a (sphereTest h) (zonal x 2) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ g ∈ modeSpan (pairing a a) (pairing a b) (sphereTest h) n,
      pairing a a (sphereTest h-g) (sphereTest h-g) ≤ ε := by
  obtain ⟨m,c,x,n,hx,he⟩ := powerApprox (evalTest F) (eval_continuous h.cont)
    (by intro y;simp [evalTest]) (√ε) (by positivity)
  refine ⟨_,_,finiteExpansion ha hb ho h h4 m c x n hx,?_⟩
  let e := sphereTest h - finiteZonal m c x n
  have hq := norm_integral_le_of_norm_le_const (μ := uniform Rot)
    (C := ε) (f := fun u : Rot => e (u.val a) * e (u.val a)) (by
      filter_upwards with u
      have hu := he _ ((unitary.norm_map u a).trans ha)
      rw [← finiteZonal_apply] at hu
      rw [Real.norm_eq_abs,abs_mul,← sq]
      exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans_eq (sq_sqrt hε.le))
  change pair a a e e ≤ ε
  apply (le_abs_self _).trans
  simpa [pair,Measure.real] using hq

theorem modalCertificate (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : @inner ℝ Space _ a b = 0)
    (h : Test F)
    (hs : let f := sphereTest h
          let m := modalEnergy (pairing a a) (pairing a b) f
          HasSum m (pairing a a f f) ∧
          HasSum (fun n => 3*(1+2*legendre n)*m n) (3*pairing a a f f + 6*pairing a b f f)) :
    Spectrum F := by
  let f := sphereTest h
  let P := pairing a a
  let Q := pairing a b
  let m := modalEnergy P Q f
  let B := 3*P f f + 6*Q f f
  have low (n : ℕ) (hn : n < 3) : m n = 0 :=
    energyLow (diagSymm a) (diagPos a) Q f hn
  have tail {g : ℕ → ℝ} {c : ℝ} (he : HasSum g c) (hz : ∀ n < 3, g n = 0) :
      HasSum (fun n => g (n+3)) c := by
    have e := (hasSum_nat_add_iff' 3).mpr he
    rw [Finset.sum_eq_zero (fun i hi => hz i (Finset.mem_range.mp hi)),sub_zero] at e
    exact e
  refine ⟨fun n => m (n+3),B,fun n => energyNonneg (diagSymm a) (diagPos a) Q f _,?_,
    tail (g := fun n => 3*(1+2*legendre n)*m n) hs.2
      (fun n hn => by dsimp only; rw [low n hn,mul_zero]),pairFrame ha hb ho h⟩
  have cf := eval_continuous h.cont
  rw [chartSphere a ha F h.cont]
  simp only [sq]
  rw [← pairDiag _ _ _ cf cf]
  exact tail hs.1 low

theorem spectrum (F : ℝ × ℝ → ℝ) (h : Test F) : Spectrum F := by
  let v := EuclideanSpace.basisFun (Fin 3) ℝ
  have ha := v.norm_eq_one 0
  have hb := v.norm_eq_one 1
  have ho := v.orthonormal.2 (show (0:Fin 3) ≠ 1 by decide)
  exact modalCertificate ha hb ho h (modalSums ha hb ho (sphereTest h)
    (modalDense ha hb ho h (fun _ hx => fourthOrth ha hx h)))

/-- Discharge all five inputs of the finite bound, using actual modal energies. -/
theorem real_transport :
    TrineBounds.projectiveCost ℝ < ((6001923/1000000:ℝ) : EReal) :=
  finiteBound polarLaw gram_eq_profile spectrum testLists dualBridge

end ProjectiveMomentLifting.JointBound
