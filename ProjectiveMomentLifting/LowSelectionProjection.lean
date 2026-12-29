import ProjectiveMomentLifting.LowSelection

/-! The three-kernel combination computes the real spherical projection residual. -/
noncomputable section
namespace ProjectiveMomentLifting.LowSelection
open MeasureTheory Borel Kernels Grouped OrbitLaw Haar ProjectiveModel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (c : Chart ℝ E)
local notation "X" => Rays c
local notation "Y" => ProjectiveModel.Frames ℝ E 3

def combination (g : F Y) : F X :=
  (patch b c).A.op g + (patch b c).tail.op g - (2:ℝ) • (patch b c).pair.op g

theorem projection_formula (f : F X) (x : X) :
    value (combination b c (frameSum c f)) x = value f x -
      3*((3*(1/2)+1)*(∫ y, height ℝ x.val y * value f (project c y) ∂sphere ℝ c.a) -
        (1/2)*(∫ y, value f (project c y) ∂sphere ℝ c.a)) := by
  have hi : Measurable (fun y => overlap (coordinates b c) x y * value f y) :=
    (Finset.measurable_sum _ (fun i _ => measurable_const.mul
      (measurable_value (coordinates b c i)))).mul (measurable_value _)
  have he : value (quadraticPart b c f) x =
      ∫ y, height ℝ x.val y * value f (project c y) ∂sphere ℝ c.a := by
    rw [quadraticPart,weighted_eval,isotropic,
      integral_map (proj_meas c).aemeasurable hi.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [Haar.support (𝕜 := ℝ) c.ha] with y hy
    rw [coordinates,overlap_height]
    exact congrArg (· * value f (project c y)) (section_height c.hs x.val hy)
  rw [combination,(patch b c).cancellation]
  change value f x - (15/2*value (quadraticPart b c f) x -
    3/2*((∫ y, value f y ∂isotropic c)*1)) = _
  rw [he,isotropic,integral_map (proj_meas c).aemeasurable
    (measurable_value f).aestronglyMeasurable]
  ring

theorem projection_bound (f : F X) (x : X) :
    |value (combination b c (frameSum c f)) x| ≤ 4*‖frameSum c f‖ := by
  have hd : Module.finrank ℝ E = 3 := by simpa using Module.finrank_eq_card_basis b.toBasis
  obtain ⟨u,hu⟩ := Positive.basis_through (𝕜 := ℝ)
    (show Module.finrank ℝ E = Fintype.card (Fin 3) by simpa using hd) (0 : Fin 3) c.ha
  have hl := Dirichlet.sphere_marginal u c.ha (by simp) 0
  rw [hu,Fintype.card_fin,Dirichlet.real_shape] at hl
  have hf : Positive.Frames ℝ (Fin (Module.finrank ℝ E)) (value f ∘ project c) 0
      ‖frameSum c f‖ := by
    rw [hd]
    intro z hz
    let y : Y := ⟨z,hz⟩
    have h := value_bound (frameSum c f) y
    rw [frameSum,sumMap_eval,Real.norm_eq_abs] at h
    rw [sub_zero]
    exact h
  have h := RealAnchor.projection hd c.ha (unit c x) (by simpa using hl)
    (phase c f) ((measurable_value f).comp (proj_meas c)) (fun _ => value_bound f _) hf
  have hx : project c x.val = x := Subtype.ext x.property
  simp only [Function.comp_apply,hx] at h
  rw [projection_formula]
  exact h

end ProjectiveMomentLifting.LowSelection
