import ProjectiveMomentLifting.CompressionCenter
import ProjectiveMomentLifting.CompressionOrbit
import ProjectiveMomentLifting.TraceFitOrbit
import ProjectiveMomentLifting.TraceFitPrice

/-! Rank averages, empirical compression, and convergence of the quotient constants. -/
noncomputable section
namespace ProjectiveMomentLifting.Sampling
open MeasureTheory Haar OrbitLaw Grouped Positive Rates Finite Filter Asymptotics
open scoped InnerProductSpace Classical
variable {K : Type} [RCLike K] {d N : ℕ}

set_option maxHeartbeats 800000 in
theorem centering (n : ℕ) (hn : n = 2 ∨ n = 1)
    (hs : GammaRatio.shape K = 1/(n:ℝ)) (had : admissible d N) :
    Centering K d N := by
  have hd := large_dimension had
  let p : Plan := ⟨d,n,by omega⟩
  have hpd : p.d = d := rfl
  have hdim : p.d = Module.finrank K (Space K d) := finrank_euclideanSpace_fin.symm
  apply center_from_prices had p hpd hs
  letI := borel (Space K d)
  letI : BorelSpace (Space K d) := ⟨rfl⟩
  intro u hu hl F hf C hb c r hr h k hk hle x hx
  let S := Submodule.span K (Set.range x)
  let T := fun y => ‖S.orthogonalProjection y‖^2
  have hdimS : Module.finrank K S = k := by simpa [S] using finrank_span_eq_card hx.linearIndependent
  have ht : ∀ᵐ y ∂sphere K u, T y ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [Haar.support hu] with y hy
    refine ⟨sq_nonneg _,?_⟩
    unfold T
    nlinarith [Submodule.norm_sq_eq_add_norm_sq_projection y S,sq_nonneg ‖Sᗮ.orthogonalProjection y‖]
  have hm : Measurable T := (S.orthogonalProjection.continuous.norm.pow 2).measurable
  obtain ⟨h1,h2⟩ := moments p hdim hu hl hx
  obtain ⟨H,hB,hend,hH,hframe,he⟩ := radialize S u hu hf hb h
    (price p.d p.a k) (by unfold price; fun_prop)
  have hep := hend k x hx (fun i => Submodule.subset_span (Set.mem_range_self i))
    (fun _ hy he => LocalFit.endpoint hx hy he h)
  have henv := LocalFit.envelope S hdimS (by omega) (N := N)
    (by rw [← hdim,hpd]; exact had) hle hr hframe hB
  rw [← hdim] at henv
  have ha : 1/2 ≤ p.a ∧ p.a ≤ 1 := by
    change 1/2 ≤ 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1
    rcases hn with rfl|rfl <;> norm_num
  have hpr := LocalFit.price_bound (d := p.d) (a := p.a) (k := k)
    (by exact_mod_cast (show 8 ≤ p.d by omega)) ha.1 ha.2 (by exact_mod_cast hk)
    hr ht hm h1 h2 hH henv
  rw [sum_price p hu hx hf hb,he]
  have hk' : (1:ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast (show 1 ≤ k by omega)
  have hkr := mul_le_mul_of_nonneg_right hk' hr.le
  rw [abs_le] at hep hpr ⊢
  constructor <;> linarith only [hep,hpr,hkr]

theorem quotient (n : ℕ) (hn : n = 2 ∨ n = 1)
    (hs : GammaRatio.shape K = 1/(n:ℝ)) (had : admissible d N) :
    Cquot K d ≤ 2 + slack d N + empirical N :=
  upper had (centering n hn hs had)

theorem limit (K : Type) [RCLike K] (n : ℕ) (hn : n = 2 ∨ n = 1)
    (hs : GammaRatio.shape K = 1/(n:ℝ)) :
    (fun d => Cquot K d - 2) =O[atTop] rate ∧ Tendsto (Cquot K) atTop (nhds 2) :=
  Intervals.asymptotic K n hn hs (fun _ _ had => quotient n hn hs had)

theorem real_limit :
    (fun d => Cquot ℝ d - 2) =O[atTop] rate ∧ Tendsto (Cquot ℝ) atTop (nhds 2) :=
  limit ℝ 2 (Or.inl rfl) Dirichlet.real_shape

theorem complex_limit :
    (fun d => Cquot ℂ d - 2) =O[atTop] rate ∧ Tendsto (Cquot ℂ) atTop (nhds 2) :=
  limit ℂ 1 (Or.inr rfl) Dirichlet.complex_shape

end ProjectiveMomentLifting.Sampling
