import ProjectiveMomentLifting.OddBeta

/-!
# Integer bounds for integrated products

The product of two monomials adds the two pairs of exponents.
Each entry of the weighted Gram matrix is rounded down only after
multiplication by both integer weights. The upper bound charges
one unit per entry, including repeated entries.
-/

noncomputable section
namespace ProjectiveMomentLifting.Odd
open MeasureTheory Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev Atom := ℕ × Slot
abbrev Cloud := List Atom

def num (p q : Atom) :=
  p.1*q.1*bot p.2*bot q.2*top (p.2+q.2)
def den (p q : Atom) :=
  top p.2*top q.2*bot (p.2+q.2)
def line (p : Atom) : Cloud → ℕ
  | [] => 0
  | q::l => num p q / den p q + line p l
def gram : Cloud → Cloud → ℕ
  | [], _ => 0
  | p::l, k => line p k + gram l k

def mix : Cloud → ℝ → ℝ
  | [], _ => 0
  | p::l, t => p.1*dens p.2 t + mix l t

def paired (p q : Atom) := ∫ t, (p.1*dens p.2 t)*(q.1*dens q.2 t) ∂μ

theorem mon_mul (p q : Slot) {t : ℝ} (ht : 0 < t) :
    mon p t * mon q t = mon (p+q) t := by
  simp only [mon,Prod.fst_add,Prod.snd_add,Nat.cast_add,add_div,Real.rpow_add ht,pow_add]
  ring

theorem mon_int (p : Slot) :
    (∫ t, mon p t ∂μ) = (top p:ℝ)/bot p := by
  have h := avg_eq p (fun _ => 1)
  unfold avg at h
  simp only [Beta.mass (ap p) (bp p),dens,mul_one,integral_const_mul] at h
  have b : (0:ℝ) < bot p := by exact_mod_cast bt p
  have t : (0:ℝ) < top p := by exact_mod_cast tp p
  field_simp at h ⊢
  linarith

theorem pair_val (p q : Atom) : paired p q = (num p q:ℝ)/den p q := by
  have e : (fun t => (p.1*dens p.2 t)*(q.1*dens q.2 t)) =ᵐ[μ]
      fun t => ((p.1:ℝ)*q.1*bot p.2*bot q.2/(top p.2*top q.2)) * mon (p.2+q.2) t := by
    filter_upwards [Beta.support (1/2) 1] with t ht
    rw [← mon_mul _ _ ht.1]
    unfold dens
    ring
  unfold paired num den
  rw [integral_congr_ae e,integral_const_mul,mon_int]
  push_cast
  ring

def Bdd (f : ℝ → ℝ) := Measurable f ∧ ∃ c : ℝ, ∀ᵐ t ∂μ, |f t| ≤ c

theorem Bdd.int {f : ℝ → ℝ} (h : Bdd f) : Integrable f μ := by
  obtain ⟨hm,c,hc⟩ := h
  exact Integrable.mono' (integrable_const c) hm.aestronglyMeasurable (by simpa using hc)

theorem Bdd.mul {f g : ℝ → ℝ} (h : Bdd f) (k : Bdd g) : Bdd (fun t => f t*g t) := by
  obtain ⟨hm,c,hc⟩ := h
  obtain ⟨km,d,kd⟩ := k
  refine ⟨hm.mul km,c*d,?_⟩
  filter_upwards [hc,kd] with t ht hu
  rw [abs_mul]
  exact mul_le_mul ht hu (abs_nonneg _) ((abs_nonneg _).trans ht)

theorem Bdd.sub {f g : ℝ → ℝ} (h : Bdd f) (k : Bdd g) : Bdd (fun t => f t-g t) := by
  obtain ⟨hm,c,hc⟩ := h
  obtain ⟨km,d,kd⟩ := k
  refine ⟨hm.sub km,c+d,?_⟩
  filter_upwards [hc,kd] with t ht hu
  exact (abs_sub _ _).trans (add_le_add ht hu)

theorem atom_bdd (p : Atom) : Bdd (fun t => p.1*dens p.2 t) := by
  refine ⟨by unfold dens mon; fun_prop, (p.1:ℝ)*((bot p.2:ℝ)/top p.2),?_⟩
  filter_upwards [Beta.support (1/2) 1] with t ht
  have h : 0 ≤ 1-t := by linarith [ht.2]
  have k := ht.1.le
  unfold dens mon
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ (Real.rpow_le_one k ht.2.le (by positivity)) (by positivity)
      (pow_le_one₀ h (by linarith)))) (by positivity)

theorem mix_bdd (l : Cloud) : Bdd (mix l) := by
  induction l with
  | nil => exact ⟨measurable_const,0,Filter.Eventually.of_forall fun _ => (abs_zero).le⟩
  | cons p l ih =>
    obtain ⟨hm,c,hc⟩ := atom_bdd p
    obtain ⟨km,d,kd⟩ := ih
    refine ⟨hm.add km,c+d,?_⟩
    filter_upwards [hc,kd] with t ht hu
    exact (abs_add_le _ _).trans (add_le_add ht hu)

theorem line_bound (p : Atom) (l : Cloud) :
    (line p l:ℝ) ≤ (∫ t, (p.1*dens p.2 t)*mix l t ∂μ) ∧
    (∫ t, (p.1*dens p.2 t)*mix l t ∂μ) ≤ (line p l:ℝ)+l.length := by
  induction l with
  | nil => simp [line,mix]
  | cons q l ih =>
    simp only [line,mix,mul_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [integral_add ((atom_bdd p).mul (atom_bdd q)).int
      ((atom_bdd p).mul (mix_bdd l)).int]
    have hd : 0 < den p q := Nat.mul_pos (Nat.mul_pos (tp _) (tp _)) (bt _)
    have hd' : (0:ℝ) < den p q := by exact_mod_cast hd
    have lo : ((num p q / den p q : ℕ):ℝ) ≤ paired p q := by
      rw [pair_val,le_div_iff₀ hd']
      exact_mod_cast Nat.div_mul_le_self _ _
    have hi : paired p q < ((num p q / den p q : ℕ):ℝ)+1 := by
      rw [pair_val,div_lt_iff₀ hd']
      rw [add_mul,one_mul]
      exact_mod_cast Nat.lt_div_mul_add hd
    unfold paired at lo hi
    constructor <;> linarith

theorem gram_bound (l k : Cloud) :
    (gram l k:ℝ) ≤ (∫ t, mix l t*mix k t ∂μ) ∧
    (∫ t, mix l t*mix k t ∂μ) ≤ (gram l k:ℝ)+l.length*k.length := by
  induction l with
  | nil => simp [gram,mix]
  | cons p l ih =>
    simp only [gram,mix,add_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [integral_add ((atom_bdd p).mul (mix_bdd k)).int
      ((mix_bdd l).mul (mix_bdd k)).int]
    constructor <;> linarith [line_bound p k]

end ProjectiveMomentLifting.Odd
