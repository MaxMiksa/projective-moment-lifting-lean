import ProjectiveMomentLifting.CyclicResidual

/-! Orthogonality and finite projection identities on the radial interval. -/

noncomputable section
namespace ProjectiveMomentLifting.Expansion
open Filter Topology Cyclic
set_option maxHeartbeats 1200000

structure Family (P : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ k, Continuous (P k)
  orth : ∀ k j, (∫ r in (0:ℝ)..1, P k (r^2)*P j (r^2)) =
    if k = j then 1/(4*(k:ℝ)+1) else 0
  span : ∀ k : ℕ, (fun t : ℝ => t^k) ∈ Submodule.span ℝ (Set.range P)
  zero : ∀ t, P 0 t = 1
  one : ∀ t, P 1 t = (3*t-1)/2
  low : ∀ k, 2 ≤ k → k ≤ 32 → P k = Cyclic.zonal k

def a (P : ℕ → ℝ → ℝ) (k : ℕ) := ∫ r in (0:ℝ)..1, density r * P k (r^2)
def coeff (P : ℕ → ℝ → ℝ) (k : ℕ) := (4*(k:ℝ)+1)*a P k

def mode (P : ℕ → ℝ → ℝ) (k : ℕ) (r : ℝ) := P k (r^2)
def approx (P : ℕ → ℝ → ℝ) (s : Finset ℕ) (r : ℝ) :=
  ∑ k ∈ s, coeff P k * mode P k r
def error (P : ℕ → ℝ → ℝ) (s : Finset ℕ) (r : ℝ) := density r - approx P s r

def pair (f g : ℝ → ℝ) := ∫ r in (0:ℝ)..1, f r * g r

theorem pair_symm (f g : ℝ → ℝ) : pair f g = pair g f := by
  simp only [pair,mul_comm]

theorem pair_sub {f g u : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hu : Continuous u) :
    pair (fun r => f r - g r) u = pair f u - pair g u := by
  simp only [pair,sub_mul]
  exact intervalIntegral.integral_sub ((hf.mul hu).intervalIntegrable _ _)
    ((hg.mul hu).intervalIntegrable _ _)

theorem pair_nonneg (f : ℝ → ℝ) : 0 ≤ pair f f :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => mul_self_nonneg _)

theorem density_cont : Continuous density :=
  (Cyclic.continuous_ev Cyclic.radial).div_const 50

variable {P : ℕ → ℝ → ℝ}

theorem mode_cont (h : Family P) (k : ℕ) : Continuous (mode P k) :=
  (h.cont k).comp (continuous_id'.pow 2)

theorem approx_cont (h : Family P) (s : Finset ℕ) : Continuous (approx P s) :=
  continuous_finset_sum _ fun k _ => continuous_const.mul (mode_cont h k)

theorem error_cont (h : Family P) (s : Finset ℕ) : Continuous (error P s) :=
  density_cont.sub (approx_cont h s)

theorem low_vanish (h : Family P) (k : ℕ) (hk : k < 2) : a P k = 0 := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simp only [a,h.zero,mul_one,density_mass]
  have e (r : ℝ) : density r * P 1 (r^2) =
      3/2*(r^2*density r) - 1/2*density r := by rw [h.one]; ring
  simp only [a,e]
  rw [intervalIntegral.integral_sub
    ((continuous_const.mul ((continuous_id'.pow 2).mul density_cont)).intervalIntegrable _ _)
    ((continuous_const.mul density_cont).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    density_mass,density_moment]
  ring

theorem pair_approx (h : Family P) (s : Finset ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    pair (approx P s) f = ∑ k ∈ s, coeff P k * pair (mode P k) f := by
  simp only [pair,approx,Finset.sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finset_sum (fun k _ =>
    (continuous_const.mul ((mode_cont h k).mul hf)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

theorem error_orth (h : Family P) (s : Finset ℕ) (j : ℕ) (hj : j ∈ s ∨ j < 2) :
    pair (error P s) (mode P j) = 0 := by
  unfold error
  rw [pair_sub density_cont (approx_cont h s) (mode_cont h j),
    pair_approx h s (mode_cont h j)]
  have e (k : ℕ) : pair (mode P k) (mode P j) =
      if k = j then 1/(4*(k:ℝ)+1) else 0 := h.orth k j
  change a P j - _ = 0
  by_cases hm : j ∈ s
  · rw [Finset.sum_eq_single_of_mem j hm (by
      intro k _ hk
      simp [e,hk]),e,if_pos rfl,coeff]
    have hn : 4*(j:ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
  · rw [Finset.sum_eq_zero (fun k hk => by
      have hn : k ≠ j := fun he => hm (he ▸ hk)
      simp [e,hn]),low_vanish h j (hj.resolve_left hm),sub_zero]

theorem error_energy (h : Family P) (s : Finset ℕ) :
    pair (error P s) (error P s) = pair (error P s) density := by
  have e : pair (approx P s) (error P s) = 0 := by
    rw [pair_approx h s (error_cont h s)]
    exact Finset.sum_eq_zero fun k hk => by
      rw [pair_symm,error_orth h s k (Or.inl hk),mul_zero]
  calc
    _ = pair density (error P s) - pair (approx P s) (error P s) :=
      pair_sub density_cont (approx_cont h s) (error_cont h s)
    _ = _ := by rw [e,sub_zero,pair_symm]

theorem finite_identity (h : Family P) (s : Finset ℕ) :
    (∫ r in (0:ℝ)..1, (error P s r)^2) =
      (∫ r in (0:ℝ)..1, density r ^ 2) - ∑ k ∈ s, (coeff P k)^2/(4*(k:ℝ)+1) := by
  simp only [pow_two]
  change pair (error P s) (error P s) = pair density density - _
  rw [error_energy h s]
  unfold error
  rw [pair_sub density_cont (approx_cont h s) density_cont,pair_approx h s density_cont]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pair_symm]
  change coeff P k * a P k = _
  unfold coeff
  have hn : 4*(k:ℝ)+1 ≠ 0 := by positivity
  field_simp
  <;> ring

end ProjectiveMomentLifting.Expansion
