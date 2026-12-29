import ProjectiveMomentLifting.JointBound

noncomputable section
open Real Set MeasureTheory
namespace ProjectiveMomentLifting.JointBound.Spherical

set_option maxHeartbeats 1200000

def point (p : ℝ × ℝ) := (√(1-p.2^2)*|cos p.1|, p.2^2)

def spherical (f : ℝ × ℝ → ℝ) := 1/π * ∫ x in (0:ℝ)..π, layer (f ∘ point) x

theorem pointCont : Continuous point := by unfold point; fun_prop

theorem sixIntegral (a b : ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∫ x in a..b, six (fun i => f i x)) =
      six (fun i => ∫ x in a..b, f i x) := by
  have h : ∀ i, IntervalIntegrable (f i) volume a b :=
    fun i => (hf i).intervalIntegrable _ _
  unfold six
  rw [intervalIntegral.integral_div]
  have h01 := (h 0).add (h 1)
  have h02 := h01.add (h 2)
  have h03 := h02.add (h 3)
  have h04 := h03.add (h 4)
  rw [intervalIntegral.integral_add h04 (h 5), intervalIntegral.integral_add h03 (h 4),
    intervalIntegral.integral_add h02 (h 3), intervalIntegral.integral_add h01 (h 2),
    intervalIntegral.integral_add (h 0) (h 1)]

theorem sixShifts (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0:ℝ)..π/6, six (fun i => f (x+i*(π/6)))) =
      (∫ x in (0:ℝ)..π, f x) / 6 := by
  rw [sixIntegral 0 (π/6) (fun i x => f (x+i*(π/6))) (by intro i; fun_prop)]
  have h (i : ℕ) :
      (∫ x in (0:ℝ)..π/6, f (x+i*(π/6))) =
        ∫ x in (i:ℝ)*(π/6)..↑(i+1)*(π/6), f x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    push_cast
    ring_nf
  simp only [six,h]
  have e (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b (μ := volume)) (hf.intervalIntegrable b c)
  rw [e, e, e, e, e]
  norm_num
  ring_nf

theorem sector (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    spherical f = 6/π * ∫ θ in (0:ℝ)..π/6, layer (circle f) θ := by
  have e (x : ℝ) : layer (circle f) x =
      six (fun i => layer (f ∘ point) (x+i*(π/6))) := by
    exact sixIntegral 0 1 (fun i r => f (polar x r i))
      (by intro i; unfold polar; fun_prop)
  simp only [e]
  rw [sixShifts _ (layerCont (hf.comp pointCont))]
  unfold spherical
  ring

end ProjectiveMomentLifting.JointBound.Spherical
