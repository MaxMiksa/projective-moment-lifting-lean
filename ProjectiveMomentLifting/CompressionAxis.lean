import ProjectiveMomentLifting.CompressionBound

noncomputable section
namespace ProjectiveMomentLifting.Sampling
open MeasureTheory Haar OrbitLaw Grouped Transfer Positive Rates
open scoped InnerProductSpace

variable {K E : Type} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

def price (d a k t : ℝ) := d * ((d*a+1)*t - a*k)

theorem excess (p : Plan) (hd : 8 ≤ p.d) :
    1 ≤ p.L ∧ p.L ≤ 2 + 8/(p.d:ℝ) := by
  have hd' : (8:ℝ) ≤ p.d := by exact_mod_cast hd
  have h : (0:ℝ) < p.z := by exact_mod_cast p.slots.2.1
  refine ⟨p.bounds.1,?_⟩
  rw [Plan.L,div_le_iff₀ h,add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < (p.d:ℝ))]
  have hz : p.d ≤ 2*p.z + 2 := by
    unfold Plan.z Plan.j Plan.r
    rcases p.valid with ⟨hn,_⟩|⟨hn,_⟩ <;> rw [hn] <;> omega
  have hz' : (p.d:ℝ) ≤ 2*p.z + 2 := by exact_mod_cast hz
  nlinarith

set_option maxHeartbeats 1000000 in
theorem axis_price (p : Plan) (hd : p.d = Module.finrank K E)
    {u x : E} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1)
    (hl : (sphere K u).map (height K u) = Beta.base p.d p.a)
    {f : E → ℝ} (hp : Phase f K) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    {c r : ℝ} (h : Frames K (Fin (Module.finrank K E)) f c r) :
    |f x - (∫ y, price p.d p.a 1 (height K x y)*f y ∂sphere K u) -
      (p.L-1)*(p.d*(∫ y, f y ∂sphere K u)-c)| ≤ (1+p.L)*r := by
  have hd' : 2 ≤ Module.finrank K E := by have := p.valid; omega
  obtain ⟨w,hw,ho⟩ := perpendicular hd' hx
  have hA := (axis_basis hx hw ho hp hf hb ⟨0,by omega⟩).bound h
  have hB := (grouped_remainder hx hw ho hp hf hb p hd).bound h
  rw [← hd] at hA hB
  let g := profile K x w f
  have ha : 0 < p.a := by
    have hn : 0 < p.n := by have := p.valid; omega
    unfold Plan.a
    positivity
  have hd₁ : (1:ℝ) < p.d := by linarith [p.dimension]
  have hm := profile_measurable (𝕜 := K) x w hf
  have hg : ∀ t ∈ Set.Ioo (0:ℝ) 1, |g t| ≤ C := fun t _ => profile_bound (𝕜 := K) x w hb t
  rw [Beta.grouped_marginal hd₁ ha _ _ hm hg] at hB
  have hi : Integrable g (Beta.base p.d p.a) :=
    Beta.bounded_integrable ha (mul_pos (sub_pos.mpr hd₁) ha) hm hg
  have ht : Integrable (fun t => t*g t) (Beta.base p.d p.a) := by
    apply Beta.bounded_integrable ha (mul_pos (sub_pos.mpr hd₁) ha) (measurable_id.mul hm) (C := C)
    intro t h'
    rw [id_eq,abs_mul,abs_of_pos h'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h'.2.le).trans (hg t h')
  have hs : Integrable (fun t => g t - t*g t) (Beta.base p.d p.a) := hi.sub ht
  have hh := disintegrate hx hw ho hu hp hf hb (b := fun _ => 1)
    measurable_const (B := 1) (fun _ _ => by simp)
  have he := disintegrate hx hw ho hu hp hf hb (b := price p.d p.a 1)
    (by unfold price; fun_prop) (B := p.d*((p.d*p.a+1)+p.a)) (by
      intro t ht'
      unfold price
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.d) ha.le,ht'.1,ht'.2])
  rw [one_axis hu hx,hl] at hh he
  simp only [one_mul] at hh
  rw [← he,← hh]
  have ei : (∫ t, price p.d p.a 1 t*g t ∂Beta.base p.d p.a) =
      p.d*((p.d*p.a+1)*(∫ t, t*g t ∂Beta.base p.d p.a) - p.a*(∫ t, g t ∂Beta.base p.d p.a)) := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub (ht.const_mul _) (hi.const_mul _),← integral_const_mul]
    congr 1
    funext t
    unfold price
    ring
  rw [ei]

  have hL := zero_le_one.trans p.bounds.1
  have eq : (∫ t, (p.j:ℝ)*(t*g t) + (p.r/((p.d:ℝ)-1))*(g t-t*g t) ∂Beta.base p.d p.a) =
      p.j*(∫ t, t*g t ∂Beta.base p.d p.a) +
      (p.r/((p.d:ℝ)-1))*((∫ t, g t ∂Beta.base p.d p.a)-(∫ t, t*g t ∂Beta.base p.d p.a)) := by
    rw [integral_add (ht.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul,
      integral_sub hi ht]
  have hmix : (∫ t, (p.d:ℝ) * (p.j*t + p.r/((p.d:ℝ)-1)*(1-t)) * g t ∂Beta.base p.d p.a) =
      p.d * (p.j*(∫ t, t*g t ∂Beta.base p.d p.a) +
      (p.r/((p.d:ℝ)-1))*((∫ t, g t ∂Beta.base p.d p.a)-(∫ t, t*g t ∂Beta.base p.d p.a))) := by
    rw [← eq,← integral_const_mul]
    congr 1
    funext t
    ring
  rw [hmix] at hB
  let m := ∫ t, g t ∂Beta.base p.d p.a
  let q := ∫ t, t*g t ∂Beta.base p.d p.a
  have aux : f x - p.d*((p.d*p.a+1)*q - p.a*m) - (p.L-1)*(p.d*m-c) =
      (f x + (p.d-1:ℝ)*g 0 - c) - p.L *
      (p.z*g 0 + p.d*(p.j*q + (p.r/((p.d:ℝ)-1))*(m-q)) - c) := by
    linear_combination g 0 * p.equator - p.d*m*p.coefficients.1 +
      (p.d:ℝ)*q*p.coefficients.2
  rw [aux]
  unfold q m g
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hA).1, mul_le_mul_of_nonneg_left (abs_le.mp hB).2 hL],
    by linarith only [(abs_le.mp hA).2, mul_le_mul_of_nonneg_left (abs_le.mp hB).1 hL]⟩

end ProjectiveMomentLifting.Sampling
