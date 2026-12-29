import ProjectiveMomentLifting.Beta

/-!
# Beta coordinates for odd dimensions

A slot (i,j) has Beta parameters ((i+1)/2,j+1). Relative to the
Beta (1/2,1) probability its density is a normalized monomial in
the square root of t and in 1-t. Double factorials give its exact
normalization, including the boundary cases i = 0 and j = 0.
-/

noncomputable section
namespace ProjectiveMomentLifting.Odd
open MeasureTheory Set
set_option maxHeartbeats 1000000

def df : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => (n+2)*df n

theorem df_pos (n : ℕ) : 0 < df n := by
  induction n using df.induct with
  | case1 => decide
  | case2 => decide
  | case3 n ih => rw [df]; positivity

abbrev Slot := ℕ × ℕ
def a (p : Slot) : ℝ := (p.1+1:ℝ)/2
def b (p : Slot) : ℝ := p.2+1
theorem ap (p : Slot) : 0 < a p := by unfold a; positivity
theorem bp (p : Slot) : 0 < b p := by unfold b; positivity
def top (p : Slot) := df (p.1-1)*df (2*p.2)
def bot (p : Slot) := df (p.1+2*p.2+1)
theorem tp (p : Slot) : 0 < top p := Nat.mul_pos (df_pos _) (df_pos _)
theorem bt (p : Slot) : 0 < bot p := df_pos _

theorem zval (p : Slot) :
    Beta.Z (a p) (b p) * (bot p:ℝ) = 2 * top p := by
  obtain ⟨i,j⟩ := p
  induction j with
  | zero =>
    have h : 0 < ((i:ℝ)+1)/2 := by positivity
    have e : Beta.Z (((i:ℝ)+1)/2) 1 = 1/(((i:ℝ)+1)/2) := by
      unfold Beta.Z Beta.weight
      simp only [sub_self, Real.rpow_zero, mul_one]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith))]
      rw [sub_add_cancel,Real.one_rpow,Real.zero_rpow h.ne',sub_zero]
    simp only [a,b,bot,top,Nat.cast_zero,zero_add,mul_zero,add_zero,e]
    cases i with
    | zero => norm_num [df]
    | succ i =>
      rw [show df (i+1+1) = (i+2)*df i by rfl]
      push_cast
      simp only [Nat.succ_sub_one,df]
      field_simp
      ring
  | succ j ih =>
    have h := Beta.recurrence (ap (i,j)) (bp (i,j))
    have k := Beta.partition (ap (i,j)) (bp (i,j))
    have e : Beta.Z (a (i,j)) (b (i,j)+1) * (a (i,j)+b (i,j)) =
        b (i,j) * Beta.Z (a (i,j)) (b (i,j)) := by
      linear_combination h + b (i,j)*k
    rw [show a (i,j+1) = a (i,j) by rfl,show b (i,j+1) = b (i,j)+1 by simp [b],
      show bot (i,j+1) = (i+2*j+1+2)*bot (i,j) by
        simp only [bot,show i+2*(j+1)+1=i+2*j+1+2 by omega,df],
      show top (i,j+1) = (2*j+2)*top (i,j) by
        simp only [top,show 2*(j+1)=2*j+2 by omega,df]; ring]
    push_cast
    unfold a b at e
    dsimp only at e
    unfold a b at ih ⊢
    dsimp only at ih ⊢
    linear_combination 2*(bot (i,j):ℝ)*e + (2*(j:ℝ)+2)*ih

def μ := Beta.law (1/2) 1
instance : IsProbabilityMeasure μ := Beta.probability (by norm_num) zero_lt_one

def mon (p : Slot) (t : ℝ) := t ^ ((p.1:ℝ)/2) * (1-t)^p.2
def dens (p : Slot) (t : ℝ) := (bot p:ℝ) / top p * mon p t
def avg (p : Slot) (f : ℝ → ℝ) := ∫ t, f t ∂Beta.law (a p) (b p)

theorem zm : Beta.Z (1/2) 1 = 2 := by
  have h := zval (0,0)
  norm_num [a,b,bot,top,df] at h
  exact h

theorem avg_eq (p : Slot) (f : ℝ → ℝ) :
    avg p f = ∫ t, dens p t * f t ∂μ := by
  unfold avg μ
  rw [Beta.integral_law (ap p) (bp p),Beta.integral_law (by norm_num) zero_lt_one,zm]
  have h : ∀ t ∈ Ioo (0:ℝ) 1, Beta.weight (1/2) 1 t * (dens p t * f t) =
      (bot p:ℝ) / top p * (Beta.weight (a p) (b p) t * f t) := by
    intro t ht
    unfold dens mon Beta.weight a b
    rw [sub_self,Real.rpow_zero,mul_one,add_sub_cancel_right,Real.rpow_natCast,
      show ((p.1:ℝ)+1)/2-1 = (1/2-1)+(p.1:ℝ)/2 by ring, Real.rpow_add ht.1]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h,integral_const_mul]
  have t : (0:ℝ) < top p := by exact_mod_cast tp p
  have z := Beta.Z_pos (ap p) (bp p)
  field_simp
  linear_combination -(∫ t in Ioo (0:ℝ) 1, Beta.weight (a p) (b p) t * f t)*zval p

end ProjectiveMomentLifting.Odd
