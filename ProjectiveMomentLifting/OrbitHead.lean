import ProjectiveMomentLifting.OrbitRows
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ProjectiveMomentLifting.Cyclic
open JointBound Haar
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000
variable {P : ℕ → ℝ → ℝ} {B : Fin 12 → Columns} {f : Space → ℝ} {C : ℝ}
    {x z : Space} {k j : ℕ}

theorem head_pair (hB : Planar B) (h : Expansion.Family P)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    gramForm (headWave P B x) (headWave P B z) = correlation (height ℝ z x) := by
  simp only [headWave,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [show Finset.Icc 2 32 = Finset.Ico 2 (33:ℕ) by decide,
    Finset.sum_Ico_eq_sum_range,correlation]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hl : 2 ≤ i+2 := by omega
  have hu : i+2 ≤ 32 := by omega
  rw [Nat.add_comm 2 i,Finset.sum_eq_single_of_mem (i+2) (by simp;omega)]
  · rw [row_pair hB hx hz hl hu hu,if_pos rfl,← Expansion.low_energy h _ hl hu]
    have hn := mult_ne hl hu
    have hn' : 4*((i+2:ℕ):ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
  · intro j hj hji
    rw [Finset.mem_Ico] at hj
    rw [row_pair hB hx hz hl hu (by omega),if_neg hji]
    ring

theorem constant_operator (t : ℝ) (i : Fin 12) : operator (fun _ => t) i = t := by
  have aux (s : Samples) : coeff s (fun _ => t) = (∑ j, s j)*t := by
    rw [coeff,Finset.sum_mul]
  have h1 : ∑ j, cosOne j = 0 := by norm_num [Fin.sum_univ_succ,cosOne]
  have h2 : ∑ j, sinOne j = 0 := by norm_num [Fin.sum_univ_succ,sinOne]
  have h3 : ∑ j, cosTwo j = 0 := by norm_num [Fin.sum_univ_succ,cosTwo]
  have h4 : ∑ j, sinTwo j = 0 := by norm_num [Fin.sum_univ_succ,sinTwo]
  rw [operator]
  simp only [aux,h1,h2,h3,h4,dc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  <;> ring

def eigenvalue (k : ℕ) : ℝ := (-1:ℝ)^k * central k / 4^k
def factorDC (k : ℕ) := 1+2*eigenvalue k

theorem factor_bound (hk : 33 ≤ k) : 4/5 ≤ factorDC k := by
  have h : 10*(central k:ℝ) ≤ (4:ℝ)^k := by exact_mod_cast central_decay k hk
  have hc : 0 ≤ (central k:ℝ) := by rw [central_eq];positivity
  have hr : |eigenvalue k| ≤ 1/10 := by
    rw [eigenvalue,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg hc,abs_of_pos (by positivity : (0:ℝ)<4^k),div_le_iff₀ (by positivity)]
    linarith
  unfold factorDC
  linarith [(abs_le.mp hr).1]

end ProjectiveMomentLifting.Cyclic
