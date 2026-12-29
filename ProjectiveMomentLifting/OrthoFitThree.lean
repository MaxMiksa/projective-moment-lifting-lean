import ProjectiveMomentLifting.OrthoFitBounds

noncomputable section
namespace ProjectiveMomentLifting.OrthoFit
open Quotient Finite OrbitLaw

set_option maxHeartbeats 1000000

theorem real_pointwise_three : Pointwise ℝ 3 4 := by
  intro f hf R hb
  obtain ⟨o,ht⟩ := traced_orbit (by decide : 2 ≤ 3) Dirichlet.real_shape f hf
  obtain ⟨M,hM⟩ := o.bounded_all
  refine ⟨affine o.A ((3:ℕ)*((3:ℕ)*(1/2:ℝ)+1)) (-((3:ℕ):ℝ)*(1/2)*o.m),?_,?_⟩
  · rw [trace_affine ht]
    simpa using o.haar.bound hb
  intro x hx
  have h := Reflection.combine (b := 0) (r := R) (o.measurable x hx) (hM x)
    (fun l hl hn hs => by simpa using (o.list_average hx l hl hn hs).bound hb)
  have hq := o.moment x hx
  have hm := o.mean x hx
  have ha := (o.axis x hx).bound hb
  push_cast at hq hm ha
  have e := Exceptional.difference (o.measurable x hx) (fun t _ => hM x t)
  rw [hq,hm] at e
  rw [eval_affine _ _ _ hx]
  push_cast
  rw [abs_le] at ha h ⊢
  constructor <;> linarith

private def plan : Grouped.Plan := ⟨3,1,by decide⟩

theorem complex_pointwise_three : Pointwise ℂ 3 4 := by
  intro f hf R hb
  obtain ⟨o,ht⟩ := traced_orbit (by decide : 2 ≤ 3) Dirichlet.complex_shape f hf
  let G : Grouping plan f := ⟨o.toOrbit,o.mixture plan rfl rfl⟩
  refine ⟨affine o.A ((3:ℕ)*((3:ℕ)*(1:ℝ)+1)) (-((3:ℕ):ℝ)*1*o.m),?_,?_⟩
  · rw [trace_affine ht]
    simpa using o.haar.bound hb
  intro x hx
  have ha := (o.axis x hx).bound hb
  have hp := (grouped_average G x hx).bound hb
  have hm := o.haar.bound hb
  rw [eval_affine _ _ _ hx]
  norm_num [plan, Grouped.Plan.z, Grouped.Plan.j, Grouped.Plan.r, G] at ha hp hm ⊢
  rw [abs_le] at ha hp hm ⊢
  constructor <;> linarith

theorem complex_three : Fits ℂ 3 3 4 := by
  apply assemble (by norm_num) (by norm_num) (by norm_num) _ complex_pointwise_three
  intro f hf r hr
  obtain ⟨G⟩ := complex_grouping plan rfl f hf
  have h := grouped_fit G hr
  rw [show 1 + plan.L = 3 by
    norm_num [plan,Grouped.Plan.L,Grouped.Plan.z,Grouped.Plan.j,Grouped.Plan.r]] at h
  exact h

end ProjectiveMomentLifting.OrthoFit
