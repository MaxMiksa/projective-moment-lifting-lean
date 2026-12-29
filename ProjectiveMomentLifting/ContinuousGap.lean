import ProjectiveMomentLifting.ChartSphere
import ProjectiveMomentLifting.SpectralAction
import ProjectiveMomentLifting.RealAnchorApprox

/-! Pass the polynomial spectral gap to continuous tests, without choosing
an infinite sequence of harmonic projections. -/
noncomputable section
namespace ProjectiveMomentLifting.JointBound
open Haar MeasureTheory Real
set_option maxHeartbeats 1000000
variable {a b : Space} {f g : Space → ℝ}

theorem pairCompare (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (cf : Continuous f) (cg : Continuous g) {M δ : ℝ}
    (hm : ∀ y, ‖y‖ = 1 → |f y| ≤ M)
    (hδ : ∀ y, ‖y‖ = 1 → |f y - g y| ≤ δ) (hd : δ ≤ 1) :
    |pair a b f f - pair a b g g| ≤ δ*(2*M+1) := by
  have ci {k : Space → ℝ} (ck : Continuous k) :
      Integrable (fun u : Rot => k (u.val a) * k (u.val b)) (uniform Rot) :=
    compactInt ((ck.comp (eval_cont a)).mul (ck.comp (eval_cont b)))
  unfold pair
  rw [← integral_sub (ci cf) (ci cg),← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := uniform Rot)
    (C := δ*(2*M+1)) (f := fun u : Rot =>
      f (u.val a)*f (u.val b) - g (u.val a)*g (u.val b)) (by
      filter_upwards with u
      have hu := (unitary.norm_map u a).trans ha
      have hv := (unitary.norm_map u b).trans hb
      have hg : |g (u.val b)| ≤ M+1 := by
        have e := abs_sub (f (u.val b)) (f (u.val b)-g (u.val b))
        rw [sub_sub_cancel] at e
        linarith [hm _ hv,hδ _ hv]
      rw [Real.norm_eq_abs,show f (u.val a)*f (u.val b) - g (u.val a)*g (u.val b) =
        f (u.val a)*(f (u.val b)-g (u.val b)) + (f (u.val a)-g (u.val a))*g (u.val b) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      have d := (abs_nonneg _).trans (hδ _ hu)
      linarith [mul_le_mul (hm _ hu) (hδ _ hv) (abs_nonneg _) ((abs_nonneg _).trans (hm _ hu)),
        mul_le_mul (hδ _ hu) hg (abs_nonneg _) d])
  simpa [Measure.real] using h

def PolyGap (a b : Space) (f : Space → ℝ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Space) (n : Fin m → ℕ),
    (∀ i, ‖x i‖ = 1) →
    let g := fun y => ∑ i, c i * height ℝ (x i) y ^ (n i)
    let e := fun y => f y - g y
    0 ≤ pair a b g g + 5/16 * pair a a g g + pair a a e e

theorem passGap (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (cf : Continuous f) (he : ∀ x, f (-x) = f x) (hp : PolyGap a b f) :
    0 ≤ pair a b f f + 5/16 * pair a a f f := by
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Space) 1).exists_bound_of_continuousOn cf.continuousOn
  let M := |B|
  have hn : 0 ≤ M := abs_nonneg _
  have hm (y : Space) (hy : ‖y‖ = 1) : |f y| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hB y (by simpa using hy)).trans (le_abs_self _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := min 1 (ε / (4*M+4))
  have hd : δ ≤ 1 := min_le_left _ _
  have hd' : 0 < δ := by unfold δ; positivity
  have ht := (le_div_iff₀ (by positivity : 0 < 4*M+4)).mp
    (show δ ≤ ε/(4*M+4) from min_le_right _ _)
  obtain ⟨m,c,x,n,hx,hh⟩ := powerApprox f cf he δ hd'
  let g (y : Space) := ∑ i, c i * height ℝ (x i) y ^ (n i)
  have cg : Continuous g := continuous_finset_sum _ fun i _ =>
    continuous_const.mul (powerCont _ _)
  have hg := hp m c x n hx
  let e (y : Space) := f y - g y
  change 0 ≤ pair a b g g + 5/16 * pair a a g g + pair a a e e at hg
  have hq : |pair a a e e| ≤ δ := by
    have q := norm_integral_le_of_norm_le_const (μ := uniform Rot)
      (C := δ) (f := fun u : Rot => e (u.val a) * e (u.val a)) (by
        filter_upwards with u
        rw [Real.norm_eq_abs,abs_mul]
        have hu : |e (u.val a)| ≤ δ := hh _ ((unitary.norm_map u a).trans ha)
        exact (mul_le_mul hu hu (abs_nonneg _) hd'.le).trans (mul_le_of_le_one_right hd'.le hd))
    simpa [pair,Measure.real] using q
  have h₁ := (abs_le.mp (pairCompare ha hb cf cg hm hh hd)).1
  have h₂ := (abs_le.mp (pairCompare ha ha cf cg hm hh hd)).1
  linarith [mul_nonneg hn hd'.le,(abs_le.mp hq).2]

theorem chartEnergy (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : @inner ℝ Space _ a b = 0)
    {F : ℝ × ℝ → ℝ} (h : Test F) (hp : PolyGap a b (evalTest F)) :
    avg (fun p => transverse F (chart p)^2) ≤ 8/9 := by
  have cf := eval_continuous h.cont
  have hg := passGap ha hb cf (by intro y; simp [evalTest]) hp
  have hf := pairFrame ha hb ho h
  rw [chartSphere a ha F h.cont]
  simp only [sq]
  rw [← pairDiag _ _ _ cf cf]
  linarith

end ProjectiveMomentLifting.JointBound
