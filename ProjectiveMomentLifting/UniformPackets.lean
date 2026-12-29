import ProjectiveMomentLifting.Discretization

/-! Rounding finite barycenters and absorbing the entire moment defect
in a fixed number of disjoint correction packets. -/
noncomputable section
namespace ProjectiveMomentLifting.UniformPackets
open MeasureTheory Set Filter
open scoped Topology
variable {X Z V W : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : X → Z}

omit [NormedSpace ℝ V] in
theorem perturb (fresh : ∀ x : X, ∀ s : Finset Z, ∀ U ∈ 𝓝 x, ∃ y ∈ U, P y ∉ s)
    {f : X → V} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (x : Fin n → X) :
    ∃ y : Fin n → X, Function.Injective (P ∘ y) ∧
      ‖(∑ i, f (y i)) - ∑ i, f (x i)‖ ≤ n * ε := by
  classical
  induction n with
  | zero => exact ⟨x,Function.injective_of_subsingleton _,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,h⟩ := ih (fun i => x i.succ)
    obtain ⟨z,hz,he⟩ := fresh (x 0) (Finset.univ.image (P ∘ y))
      (f ⁻¹' Metric.ball (f (x 0)) ε) (hf.continuousAt (Metric.ball_mem_nhds _ hε))
    change dist (f z) (f (x 0)) < ε at hz
    rw [dist_eq_norm] at hz
    have hn (i) : P z ≠ P (y i) := fun e => he (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)
    refine ⟨Fin.cons z y,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [hn,Ne.symm (hn _),show ∀ i j, P (y i) = P (y j) ↔ i = j from
          fun i j => hy.eq_iff]
    · rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun i => f (x i))]
      simp only [Fin.cons_zero,Fin.cons_succ,Nat.cast_succ]
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add hz.le h).trans_eq (by ring))

omit [TopologicalSpace X] in
theorem rounded {m : ℕ} (w : Fin m → ℝ) (x : Fin m → X) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i = 1) (f : X → V) (he : ∑ i, w i • f (x i) = 0) (N : ℕ) :
    ∃ (n : ℕ) (z : Fin n → X), (N:ℝ) ≤ n + (m:ℝ) ∧
      ‖∑ i, f (z i)‖ ≤ ∑ i, ‖f (x i)‖ := by
  classical
  let a := fun i => ⌊(N:ℝ)*w i⌋₊
  let I := Σ i, Fin (a i)
  let e := (Fintype.equivFin I).symm
  refine ⟨_,fun j => x (e j).1,?_,?_⟩
  · simp only [I,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (Nat.lt_floor_add_one ((N:ℝ)*w i)).le)
    rw [← Finset.mul_sum,hm,mul_one,Finset.sum_add_distrib] at h
    simpa [a] using h
  · rw [e.sum_comp (fun i : I => f (x i.1)),Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← sub_zero (∑ i, a i • f (x i)),← (smul_zero (N:ℝ) : (N:ℝ) • (0:V) = 0),← he,
      Finset.smul_sum,← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_nonneg
        (Nat.cast_nonneg N) (hw i))))]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Nat.lt_floor_add_one ((N:ℝ)*w i)])

omit [TopologicalSpace X] [NormedSpace ℝ V] in
theorem combine {m n : ℕ} (x : Fin m → X) (y : Fin n → X)
    (hx : Function.Injective (P ∘ x)) (hy : Function.Injective (P ∘ y))
    (hd : ∀ j, ∀ i, P (y j) ≠ P (x i)) (f : X → V) :
    ∃ z : Fin (m+n) → X, Function.Injective (P ∘ z) ∧
    ∑ i, f (z i) = (∑ i, f (x i)) + ∑ j, f (y j) := by
  refine ⟨Fin.append x y,?_,by simp [Fin.sum_univ_add]⟩
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [hd, Ne.symm (hd _ _),show ∀ i j, P (x i) = P (x j) ↔ i = j from fun i j => hx.eq_iff,
      show ∀ i j, P (y i) = P (y j) ↔ i = j from fun i j => hy.eq_iff]


def Packet (P : X → Z) (h : X → V) (k : ℕ) (v : V) :=
  ∀ s : Finset Z, ∃ y : Fin k → X,
    Function.Injective (P ∘ y) ∧ (∀ i, P (y i) ∉ s) ∧ ∑ i, h (y i) = v

omit [TopologicalSpace X] in
theorem many {h : X → V} {k : ℕ} {v : V} (hp : Packet P h k v) (J : ℕ) :
    Packet P h (J*k) ((J:ℝ) • v) := by
  classical
  induction J with
  | zero =>
    rw [Nat.zero_mul,Nat.cast_zero,zero_smul]
    intro s
    exact ⟨Fin.elim0,Function.injective_of_subsingleton _,fun i => Fin.elim0 i,by simp⟩
  | succ J ih =>
    rw [Nat.succ_mul]
    intro s
    obtain ⟨x,hx,hs,h₁⟩ := ih s
    obtain ⟨y,hy,ht,h₂⟩ := hp (s ∪ Finset.univ.image (P ∘ x))
    have hn (j i) : P (y j) ≠ P (x i) := fun e => ht j
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩))
    refine ⟨Fin.append x y,?_,?_,?_⟩
    · intro i j
      cases i using Fin.addCases <;> cases j using Fin.addCases <;>
        simp [hn, Ne.symm (hn _ _),show ∀ i j, P (x i) = P (x j) ↔ i = j from fun i j => hx.eq_iff,
          show ∀ i j, P (y i) = P (y j) ↔ i = j from fun i j => hy.eq_iff]
    · intro i
      cases i using Fin.addCases with
      | left i => simpa using hs i
      | right j => simpa using (show P (y j) ∉ s from fun e => ht j (Finset.mem_union_left _ e))
    · simp [Fin.sum_univ_add,h₁,h₂,add_smul]

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

set_option maxHeartbeats 800000 in
theorem approximate (μ : Measure X) [IsProbabilityMeasure μ]
    (fresh : ∀ x : X, ∀ s : Finset Z, ∀ U ∈ 𝓝 x, ∃ y ∈ U, P y ∉ s)
    {h : X → V} (hc : Continuous h) (hm : ∫ x, h x ∂μ = 0)
    (corr : ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ z ∈ Submodule.span ℝ (range h),
      ‖z‖ < δ → Packet P h k z)
    {g : X → W} (hg : Continuous g) (hz : ∫ x, g x ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (y : Fin n → X), 0 < n ∧ Function.Injective (P ∘ y) ∧
      ∑ i, h (y i) = 0 ∧ ‖∑ i, g (y i)‖ < n*ε := by
  classical
  let f : X → V × W := fun x => (h x,g x)
  have hf : Continuous f := hc.prodMk hg
  obtain ⟨m,w,x,_,hw,hs,he⟩ := Discretization.atomic μ hf
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h0 : ∫ x, f x ∂μ = 0 := by
    ext
    · change (ContinuousLinearMap.fst ℝ V W) (∫ x, f x ∂μ) = 0
      rw [← ContinuousLinearMap.integral_comp_comm _ hi]
      exact hm
    · change (ContinuousLinearMap.snd ℝ V W) (∫ x, f x ∂μ) = 0
      rw [← ContinuousLinearMap.integral_comp_comm _ hi]
      exact hz
  let B := (∑ i, ‖f (x i)‖) + 1
  have hB : 0 < B := by unfold B; exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => norm_nonneg _) zero_lt_one
  obtain ⟨k,δ,hδ,cp⟩ := corr
  obtain ⟨J,hJ⟩ := exists_nat_gt (B/δ)
  rw [div_lt_iff₀ hδ] at hJ
  have hj : 0 < (J:ℝ) := pos_of_mul_pos_left (hB.trans hJ) hδ.le
  obtain ⟨C,hC⟩ := (isCompact_range hg).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt ((B+(J*k:ℕ)*|C|)/ε + m)
  obtain ⟨n,z,hn,hl⟩ := rounded w x hw hs f (he.trans h0) N
  have ha : (B+(J*k:ℕ)*|C|)/ε < n := by linarith
  rw [div_lt_iff₀ hε] at ha
  have np := pos_of_mul_pos_left (lt_trans (by positivity) ha) hε.le
  obtain ⟨u,hu,hd⟩ := perturb fresh hf (inv_pos.mpr np) z
  rw [mul_inv_cancel₀ np.ne'] at hd
  have hu' : ‖∑ i, f (u i)‖ ≤ B :=
    by
      have h₁ := norm_add_le ((∑ i, f (u i)) - ∑ i, f (z i)) (∑ i, f (z i))
      rw [sub_add_cancel] at h₁
      unfold B
      linarith
  rw [Prod.norm_def,max_le_iff] at hu'
  simp only [Prod.fst_sum,Prod.snd_sum,f] at hu'
  let H := ∑ i, h (u i)
  have hs' : H ∈ Submodule.span ℝ (range h) :=
    Submodule.sum_mem _ fun i _ => Submodule.subset_span (mem_range_self _)
  have hn' : ‖(J:ℝ)⁻¹ • (-H)‖ < δ := by
    rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hj),inv_mul_lt_iff₀ hj]
    exact hu'.1.trans_lt hJ
  obtain ⟨v,hv,hvu,he'⟩ := many (cp _ (Submodule.smul_mem _ _ (Submodule.neg_mem _ hs')) hn') J
    (Finset.univ.image (P ∘ u))
  rw [smul_inv_smul₀ hj.ne'] at he'
  obtain ⟨y,hy,hy'⟩ := combine u v hu hv (fun j i e =>
    hvu j (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)) f
  refine ⟨_,y,by have : 0 < n := by exact_mod_cast np
                 omega,hy,?_,?_⟩
  · have h₁ := congrArg Prod.fst hy'
    simp only [Prod.fst_add,Prod.fst_sum,f,he'] at h₁
    exact h₁.trans (add_neg_cancel _)
  · have h₂ := congrArg Prod.snd hy'
    simp only [Prod.snd_add,Prod.snd_sum,f] at h₂
    rw [h₂,Nat.cast_add,add_mul]
    apply (norm_add_le _ _).trans_lt
    have hv' : ‖∑ i, g (v i)‖ ≤ (J*k:ℕ)*|C| := by
      apply (norm_sum_le _ _).trans
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        (hC (g (v i)) (mem_range_self _)).trans (le_abs_self _))
    exact ((add_le_add hu'.2 hv').trans_lt ha).trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (J*k)) hε.le))

end ProjectiveMomentLifting.UniformPackets
