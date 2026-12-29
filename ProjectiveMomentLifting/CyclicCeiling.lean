import ProjectiveMomentLifting.CyclicBounds
import ProjectiveMomentLifting.CyclicMoment

noncomputable section
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (a b : Law ι) (x : ι → E) :=
  let f := fun i j => defect (overlap x i j)
  pairAvg a b f - (pairAvg a a f + pairAvg b b f)/2

theorem average_bounds {l u w c d : ℝ} (h : Envelope l u w c d)
    (a b : Law ι) (x : ι → E) (ht : ∀ i j, overlap x i j ∈ Set.Icc (0:ℝ) 1) :
    -c + l*⟪mean a x, mean b x⟫ ≤
      1000000000 * pairAvg a b (fun i j => defect (overlap x i j)) + w * pairAvg a b (second x) ∧
      1000000000 * pairAvg a b (fun i j => defect (overlap x i j)) + w * pairAvg a b (second x)
        ≤ d + u*⟪mean a x, mean b x⟫ := by
  have lo := avg_mono a b (f := fun i j => -c + l*overlap x i j)
    (g := fun i j => 1000000000 * defect (overlap x i j) + w * second x i j)
    (fun i j => (h _ (ht i j)).1)
  have hi := avg_mono a b (g := fun i j => d + u*overlap x i j)
    (f := fun i j => 1000000000 * defect (overlap x i j) + w * second x i j)
    (fun i j => (h _ (ht i j)).2)
  simp only [avg_add, avg_const, avg_mul, avg_overlap] at lo hi
  exact ⟨lo, hi⟩

theorem energy_bound (a b : Law ι) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (hab : mean a x = mean b x) (ht : ∀ i j, overlap x i j ∈ Set.Icc (0:ℝ) 1)
    {l u w c d : ℝ} (h : Envelope l u w c d) (hw : 0 ≤ w) :
    let p := ⟪mean b x, mean b x⟫
    1000000000 * energy a b x ≤ d + c + (u-l)*p + w*(1-p)^2 := by
  have aa := (average_bounds h a a x ht).1
  have bb := (average_bounds h b b x ht).1
  have ab := (average_bounds h a b x ht).2
  rw [hab] at aa ab
  unfold energy
  dsimp only
  linarith [mul_le_mul_of_nonneg_left (second_gap a b x hx hab) hw]

theorem finite_ceiling (a b : Law ι) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (hab : mean a x = mean b x) (hn : ∀ i j, 0 ≤ ⟪x i,x j⟫) :
    energy a b x + 25/16 * (49/1000000) ≤ 38885/1000000 := by
  have ht (i j : ι) : overlap x i j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hn i j, by simpa [hx, overlap] using real_inner_le_norm (x i) (x j)⟩
  let p := ⟪mean b x, mean b x⟫
  have h0 : 0 ≤ p := real_inner_self_nonneg
  have h1 : p ≤ 1 := by
    have h := avg_mono b b (f := overlap x) (g := fun _ _ => 1) (fun i j => (ht i j).2)
    rwa [avg_overlap, avg_const] at h
  by_cases h2 : p ≤ 50/100
  · have e := energy_bound a b x hx hab ht envelope0 (by norm_num)
    have q : 0 ≤ (p-0/100)*(50/100-p) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [p] at *
    linarith
  by_cases h3 : p ≤ 55/100
  · have e := energy_bound a b x hx hab ht envelope1 (by norm_num)
    have q : 0 ≤ (p-50/100)*(55/100-p) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [p] at *
    linarith
  by_cases h4 : p ≤ 60/100
  · have e := energy_bound a b x hx hab ht envelope2 (by norm_num)
    have q : 0 ≤ (p-55/100)*(60/100-p) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [p] at *
    linarith
  by_cases h5 : p ≤ 65/100
  · have e := energy_bound a b x hx hab ht envelope3 (by norm_num)
    have q : 0 ≤ (p-60/100)*(65/100-p) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [p] at *
    linarith
  by_cases h6 : p ≤ 75/100
  · have e := energy_bound a b x hx hab ht envelope4 (by norm_num)
    have q : 0 ≤ (p-65/100)*(75/100-p) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [p] at *
    linarith
  · have e := energy_bound a b x hx hab ht envelope5 (by norm_num)
    have q : 0 ≤ (p-75/100)*(100/100-p) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [p] at *
    linarith

end ProjectiveMomentLifting.Cyclic
