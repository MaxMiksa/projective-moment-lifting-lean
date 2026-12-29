import ProjectiveMomentLifting.RadialNet

noncomputable section
namespace ProjectiveMomentLifting.Radial
open MeasureTheory Finset
variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {k : ℕ} {x : Fin k → A} {w : Fin k → ℝ} {ι : Type*} [Fintype ι]

def Exact (μ : Measure A) (x : Fin k → A) (w : Fin k → ℝ) (f : A → ℝ) :=
  (∑ i, w i*f (x i)) = ∫ u, f u ∂μ

lemma linear_exact {g : ι → A → ℝ} (hg : ∀ j, Continuous (g j))
    (h : ∀ j, Exact μ x w (g j)) (a : ι → ℝ) :
    Exact μ x w (fun u => ∑ j, a j*g j u) := by
  unfold Exact at *
  simp_rw [mul_sum]
  rw [sum_comm,integral_finset_sum _ (fun j _ => (int_cont μ (hg j)).const_mul (a j))]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul,← h j,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma bilinear_exact {g : ι → A → ℝ} (hg : ∀ j, Continuous (g j))
    (h : ∀ j l, Exact μ x w (fun u => g j u*g l u)) (a b : ι → ℝ) :
    Exact μ x w (fun u => (∑ j, a j*g j u)*(∑ l, b l*g l u)) := by
  let G (j : ι × ι) (u : A) := g j.1 u*g j.2 u
  have hc (j) : Continuous (G j) := (hg _).mul (hg _)
  have e := linear_exact hc (fun j => h j.1 j.2) (fun j => a j.1*b j.2)
  convert e using 1
  funext u
  rw [Fintype.sum_prod_type,sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold G
  ring

lemma separate (q : Fin k → ℝ) (v : Fin k → ι → ℝ) (y : ι → ℝ)
    (h : ∀ t : ι → ℝ, (t = y ∨ ∃ i, t = v i) →
      (∑ i, q i*(∑ j, t j*v i j)) = ∑ j, y j*t j) :
    ∀ j, ∑ i, q i*v i j = y j := by
  let d j := (∑ i, q i*v i j)-y j
  have ortho (t : ι → ℝ) (ht : t = y ∨ ∃ i, t = v i) : ∑ j, d j*t j = 0 := by
    have a := h t ht
    simp_rw [mul_sum] at a
    rw [sum_comm] at a
    simp only [d,sub_mul,sum_sub_distrib,sum_mul]
    rw [sub_eq_zero,← a]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have zero : ∑ j, d j^2 = 0 := by
    have e (j) : d j^2 = d j*((∑ i, q i*v i j)-y j) := sq _
    simp_rw [e,mul_sub,mul_sum]
    rw [sum_sub_distrib,sum_comm,ortho y (.inl rfl),sub_zero]
    apply sum_eq_zero
    intro i _
    rw [show (∑ j, d j*(q i*v i j)) = q i*∑ j, d j*v i j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring,
      ortho (v i) (.inr ⟨i,rfl⟩),mul_zero]
  intro j
  have l := single_le_sum (f := fun j => d j^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  apply sub_eq_zero.mp
  change d j = 0
  exact sq_eq_zero_iff.mp (le_antisymm (l.trans_eq zero) (sq_nonneg _))
