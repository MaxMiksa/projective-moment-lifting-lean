import ProjectiveMomentLifting.CompressionMatrix
import ProjectiveMomentLifting.Compression

noncomputable section
namespace ProjectiveMomentLifting.Sampling
open MeasureTheory Haar OrbitLaw Grouped Transfer Positive Rates Quotient Finite
open scoped InnerProductSpace Classical
variable {K : Type} [RCLike K] {d N : ℕ}
local notation "V" => Space K d

theorem large_dimension (hn : admissible d N) : 16 ≤ d := by
  obtain ⟨hN,hd,hp,hs⟩ := hn
  have hr : 0 < (repeats d N:ℝ) := by exact_mod_cast hp
  have h : 36 * slots N ≤ repeats d N := by
    have h' : 36*(slots N:ℝ) ≤ repeats d N := by simpa using (div_le_iff₀ hr).mp hs
    exact_mod_cast h'
  have h' : repeats d N ≤ d := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  unfold slots at h
  omega

theorem small_sum {g : V → ℝ} (hu : ∀ x, ‖x‖ = 1 → |g x| ≤ 4)
    {k : ℕ} (hk : k < 16) {x : Fin k → V} (hx : Orthonormal K x) :
    |∑ i, g (x i)| ≤ 150 * Real.sqrt k := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hu _ (hx.1 i))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hk' : (k:ℝ) < 16 := by exact_mod_cast hk
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have ht : Real.sqrt k ≤ 4 := by nlinarith
  nlinarith [Real.sqrt_nonneg (k:ℝ)]

theorem shift_sum {p : Plan} {k : ℕ} (hk : 16 ≤ k) (hle : k ≤ p.d/2)
    {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ 16/(p.d:ℝ)*r)
    {g q : Fin k → ℝ}
    (he : |(∑ i, g i) - (∑ i, q i)| ≤ 142 * Real.sqrt k * r) :
    |∑ i, (g i - (q i + s))/r| ≤ 150*Real.sqrt k := by
  have hd : (0:ℝ) < p.d := by exact_mod_cast (show 0 < p.d by omega)
  have hl : 2*(k:ℝ) ≤ p.d := by exact_mod_cast (show 2*k ≤ p.d by omega)
  have hv : (k:ℝ)*(16/(p.d:ℝ)) ≤ 8 := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith
  have ht : 1 ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast (show 1 ≤ k by omega)
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,abs_div,abs_of_pos hr,div_le_iff₀ hr,
    ← sub_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  linarith only [he,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hv hr.le,mul_le_mul_of_nonneg_right ht hr.le]

set_option maxHeartbeats 1000000 in
theorem center_from_prices (hn : admissible d N) (p : Plan) (hpd : p.d = d)
    (hshape : GammaRatio.shape K = p.a)
    (rank : letI := borel V
            letI : BorelSpace V := ⟨rfl⟩
            ∀ u : V, ‖u‖ = 1 → (sphere K u).map (height K u) = Beta.base p.d p.a →
              ∀ F : V → ℝ, Measurable F → ∀ C : ℝ, (∀ y, |F y| ≤ C) →
              ∀ c r : ℝ, 0 < r → Frames K (Fin (Module.finrank K V)) F c r →
              ∀ k : ℕ, 16 ≤ k → k ≤ rankCap N → ∀ x : Fin k → V, Orthonormal K x →
              |(∑ i, F (x i)) -
                (∑ i, ∫ y, price p.d p.a 1 (height K (x i) y)*F y ∂sphere K u)| ≤
                  142 * Real.sqrt k * r) :
    Centering K d N := by
  letI := borel V
  letI : BorelSpace V := ⟨rfl⟩
  have hd := large_dimension hn
  have hdim : p.d = Module.finrank K V := hpd.trans finrank_euclideanSpace_fin.symm
  obtain ⟨u,hu,hβ⟩ := Dirichlet.axis (E := V) (n := p.n) (by omega) hshape
  rw [← hdim] at hβ
  intro f hf r hr h
  obtain ⟨F,C,c,hm,hp,hb,he,hf'⟩ := extend_ray hf h
  obtain ⟨A,hA,hq⟩ := price_matrix p hpd hu hm hb
  let z := p.d*(∫ y, F y ∂sphere K u) - c
  have hz : |z| ≤ r := by
    have h' := (haar_basis hu hm hb).bound hf'
    rw [← hdim] at h'
    exact h'
  let s := 16/(p.d:ℝ)*z
  obtain ⟨hs,hs'⟩ := shift p (by omega) hr hz
  let B := affine A 1 s
  have eh (x : V) (hx : ‖x‖ = 1) :
      residual f B r x =
        (F x - ((∫ y, price p.d p.a 1 (height K x y)*F y ∂sphere K u) + s))/r := by
    unfold residual B
    rw [eval_affine _ _ _ (unit_vec hx),one_mul,hq x hx,he x hx]
  have hunit (x : V) (hx : ‖x‖ = 1) : |residual f B r x| ≤ 4 := by
    rw [eh x hx,abs_div,abs_of_pos hr,div_le_iff₀ hr,← sub_sub]
    exact hs' _ (axis_price p hdim hu hx hβ hp hm hb hf')
  refine ⟨B,hermitian_affine hA _ _,hunit,?_⟩
  intro k hle x hx
  by_cases hk : k < 16
  · exact small_sum hunit hk hx
  have hlarge := rank u hu hβ F hm C hb c r hr hf' k (by omega) hle x hx
  simp_rw [fun i => eh _ (hx.1 i)]
  exact shift_sum (p := p) (by omega) (by rw [hpd]; exact hle.trans hn.2.1) hr hs hlarge

end ProjectiveMomentLifting.Sampling
