import ProjectiveMomentLifting.DimensionBounds
import ProjectiveMomentLifting.TrineBounds

noncomputable section
open MeasureTheory Finset ComplexConjugate
open scoped ENNReal
namespace ProjectiveMomentLifting.PhaseLift
open Triangles DimensionBounds TrineBounds Quotient Slopes

/-- Uniform parameter for the common phase of the last row. -/
def angleLaw : Measure ℝ :=
  (ENNReal.ofReal period)⁻¹ • volume.restrict (Set.Ioc 0 period)

instance angleLaw_probability : IsProbabilityMeasure angleLaw := by
  constructor
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr period_pos).ne'
      ENNReal.ofReal_ne_top]

def point (r : Row) (z : ℂ) : MatrixSpace := projector (K := ℂ) ![r.1,r.2,z]

theorem point_cont (r : Row) : Continuous (point r) := by
  apply continuous_projector.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id

def kernel (r : Row) : Measure MatrixSpace :=
  angleLaw.map (fun t => point r (circle t * ↑(Real.sqrt (1-p r))))

/-- Translation of the angular parameter preserves the entire law, including
its values on discontinuous indicator tests. -/
theorem rotate (r : Row) (z : ℂ) :
    angleLaw.map (fun t => point r (circle t * z)) =
      angleLaw.map (fun t => point r (circle t * ↑‖z‖)) := by
  let F (w : ℂ) (t : ℝ) := point r (circle t * w)
  have hm (w : ℂ) : Measurable (F w) :=
    ((point_cont r).comp (circle_cont.mul continuous_const)).measurable
  apply Measure.ext
  intro s hs
  let g (t : ℝ) := s.indicator (1 : MatrixSpace → ℝ) (F ↑‖z‖ t)
  have hg (a b : ℝ) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    change Integrable ((s.indicator (1 : MatrixSpace → ℝ)) ∘ F ↑‖z‖)
      (volume.restrict (Set.uIoc a b))
    have hm' : Measurable (s.indicator (1 : MatrixSpace → ℝ)) :=
      measurable_const.indicator hs
    have hi : IntervalIntegrable (fun _ => (1 : ℝ)) volume a b :=
      continuous_const.intervalIntegrable _ _
    apply (intervalIntegrable_iff.mp hi).mono' (hm'.comp (hm _)).aestronglyMeasurable
    filter_upwards with t
    simp only [Function.comp_apply,Set.indicator]
    split <;> simp
  have e : (fun t => s.indicator (1 : MatrixSpace → ℝ) (F z t)) =
      fun t => g (t+z.arg) := by
    funext t
    unfold g F
    rw [circle_add, mul_assoc, mul_comm (circle z.arg), circle, circle,
      Complex.norm_mul_exp_arg_mul_I]
  have k := intervalIntegral.integral_comp_add_right (a := 0) (b := z.arg) g period
  have hp : (fun t => g (t+period)) = g := by funext t; simp [g,F,circle_period]
  rw [hp,zero_add,add_comm z.arg period] at k
  have h (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals (hg a b) (hg b c)
  have he : (∫ t in (0:ℝ)..period, s.indicator (1 : MatrixSpace → ℝ) (F z t)) =
      ∫ t in (0:ℝ)..period, g t := by
    rw [e, intervalIntegral.integral_comp_add_right, zero_add]
    linarith [h 0 z.arg (period+z.arg), h 0 period (period+z.arg)]
  have eval (w : ℂ) : (angleLaw.map (F w)).real s =
      ((ENNReal.ofReal period)⁻¹).toReal *
      ∫ t in (0:ℝ)..period, s.indicator (1 : MatrixSpace → ℝ) (F w t) := by
    have hm' : Measurable (s.indicator (1 : MatrixSpace → ℝ)) :=
      measurable_const.indicator hs
    rw [← integral_indicator_one hs, integral_map (hm w).aemeasurable
      hm'.aestronglyMeasurable, angleLaw,
      integral_smul_measure, smul_eq_mul, intervalIntegral.integral_of_le period_pos.le]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (eval z).trans ((congrArg (_ * ·) he).trans (eval ↑‖z‖).symm)

theorem boundary {x y : ℝ} (h : p (realRow x y) = 1) :
    kernel (realRow x y) = atom (realRow x y) := by
  have he : point (realRow x y) 0 = projector (realPlane (K := ℝ) (realRow x y)) := by
    have he' (i : Fin 3) :
        embed (![ (realRow x y).1,(realRow x y).2,(0:ℂ)] i) =
          embed (realPlane (K := ℝ) (realRow x y) i) := by
      fin_cases i <;> rfl
    funext i j
    exact congrArg₂ (· * ·) (he' i) (congrArg conj (he' j))
  simp [kernel,h,he,Measure.map_const,atom]

theorem columns {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hu : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    Quotient.Basis (fun i j => U j i) := by
  constructor
  · intro a b
    have h := Matrix.mem_unitaryGroup_iff.mp hu
    change U * U.conjTranspose = 1 at h
    simpa [Matrix.mul_apply,Matrix.one_apply,Complex.star_def] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) h
  · intro a b
    have h := Matrix.mem_unitaryGroup_iff'.mp hu
    change U.conjTranspose * U = 1 at h
    simpa [Matrix.mul_apply,Matrix.one_apply,Complex.star_def,mul_comm,eq_comm] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M b a) h

/-- Each projected frame lifts to a probability law on ordered bases.
The marginal of each column depends only on its two prescribed entries. -/
theorem frame_law {r : Fin 3 → Row} (hr : Frame univ r) :
    ∃ μ : Measure (Bases ℂ), IsProbabilityMeasure μ ∧
      marginal μ = ∑ i, kernel (r i) := by
  obtain ⟨z,hz,hn⟩ := complete_frame hr
  let b : ℝ → Bases ℂ := fun t =>
    ⟨fun i => ![(r i).1,(r i).2,circle t * z i],
      by
        have e : (fun i => ![(r i).1,(r i).2,circle t * z i]) =
            fun i j => rows (fun k => (r k).1) (fun k => (r k).2)
              (fun k => circle t * z k) j i := by
          funext i j
          fin_cases j <;> rfl
        rw [e]
        exact columns (hz (circle t) (Complex.norm_exp_ofReal_mul_I _))⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact circle_cont.mul continuous_const
  refine ⟨angleLaw.map b, isProbabilityMeasure_map hb.measurable.aemeasurable, ?_⟩
  unfold marginal
  apply sum_congr rfl
  intro i _
  rw [Measure.map_map (coordinate_measurable i) hb.measurable]
  change angleLaw.map (fun t => point (r i) (circle t * z i)) = _
  rw [rotate, hn]
  rfl

end ProjectiveMomentLifting.PhaseLift
