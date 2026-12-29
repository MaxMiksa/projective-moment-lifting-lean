import ProjectiveMomentLifting.CyclicParity

noncomputable section
open Real Set
namespace ProjectiveMomentLifting.Cyclic

def interleave : List ℤ → List ℤ
  | [] => []
  | a :: p => a :: 0 :: interleave p

theorem ev_interleave (p : List ℤ) (r : ℝ) : ev r (interleave p) = ev (r^2) p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [interleave, ev, ev, ih, ev, Int.cast_zero]; ring

theorem interleave_length (p : List ℤ) : (interleave p).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [interleave, List.length_cons, ih]; omega

def momentCheck (k : ℕ) := (List.range k).all fun i =>
  decide (primitive (2*i) (interleave (leg k)) = 0)

def highCommon : ℤ := fact 130
def highPrimitive (n : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c*(highCommon/(n+1:ℤ)) + highPrimitive (n+1) p

def orthCheck (k : ℕ) := (List.range k).all fun i =>
  decide (highPrimitive (2*i) (interleave (leg k)) = 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_orth : (List.range 33).all orthCheck = true := by decide +kernel

theorem highCommon_pos : 0 < (highCommon:ℝ) := Int.cast_pos.mpr (by decide +kernel)

theorem highDivides (n : ℕ) (hn : n < 130) :
    ((highCommon / (n+1:ℤ) : ℤ):ℝ) = (highCommon:ℝ)/(n+1) := by
  have h : (List.range 130).all (fun j => decide
      (highCommon / (j+1:ℤ) * (j+1:ℤ) = highCommon)) = true := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr hn))
  apply (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).mpr
  exact_mod_cast e

theorem highPrimitive_spec (p : List ℤ) (n : ℕ) (hn : n + p.length ≤ 130) :
    (∫ r in (0:ℝ)..1, r^n * ev r p) = (highPrimitive n p:ℝ)/highCommon := by
  induction p generalizing n with
  | nil => simp [ev, highPrimitive]
  | cons c p ih =>
    simp only [List.length_cons] at hn
    have e (r : ℝ) : r^n * ev r (c::p) = r^n * c + r^(n+1) * ev r p := by
      rw [ev, pow_succ]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add
      (((continuous_id'.pow n).mul continuous_const).intervalIntegrable _ _)
      (((continuous_id'.pow (n+1)).mul (continuous_ev p)).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_pow, ih (n+1) (by omega),
      highPrimitive, Int.cast_add, Int.cast_mul, highDivides n (by omega)]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have h := highCommon_pos
    field_simp


theorem leg_ann (k : ℕ) (hk : k ≤ 32) : Ann k (fun t => ev t (leg k)) := by
  intro i hi
  have e := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp all_orth k (List.mem_range.mpr (by omega))) i (List.mem_range.mpr hi))
  have h := highPrimitive_spec (interleave (leg k)) (2*i) (by
    rw [interleave_length, leg, List.length_map, List.length_range]; omega)
  rw [e, Int.cast_zero, zero_div] at h
  rw [ip_sym]
  simpa only [ip, ev_interleave, pow_mul] using h

theorem ip_unique {f : ℝ → ℝ} (hf : Continuous f) (h : ip f f = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t = 0 := by
  intro t ht
  by_contra hn
  have hp : 0 < ip f f := by
    apply intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
      (fun _ _ => mul_self_nonneg _)
    refine ⟨√t, ⟨sqrt_nonneg _, by exact sqrt_le_one.mpr ht.2⟩, ?_⟩
    rw [Real.sq_sqrt ht.1]
    exact mul_self_pos.mpr hn
  exact hp.ne' h

theorem proportional {n : ℕ} {f g : ℝ → ℝ}
    (lf : Low (n+1) f) (lg : Low (n+1) g) (af : Ann n f) (ag : Ann n g)
    (hg : g 1 ≠ 0) : ∃ c : ℝ, ∀ t ∈ Icc (0:ℝ) 1, f t = c*g t := by
  let p := fun t : ℝ => t^n
  have cp : Continuous p := by unfold p; fun_prop
  have h : ip g p ≠ 0 := by
    intro hh
    have aa : Ann (n+1) g := by
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact hh
      · exact ag _ hl
    exact hg (ip_unique lg.1 (lg.2 g lg.1 aa) 1 ⟨zero_le_one,le_rfl⟩)
  let c := -(ip f p / ip g p)
  have l := lf.add (lg.smul c)
  have a : Ann (n+1) (fun t => f t + c*g t) := by
    intro i hi
    rw [ip_sym, ip_add (by fun_prop) lf.1 (lg.smul c).1, ip_smul, ip_sym _ f, ip_sym _ g]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · change ip f p + c * ip g p = 0
      unfold c
      rw [ neg_mul, div_mul_cancel₀ _ h, add_neg_cancel]
    · rw [af _ hl, ag _ hl, mul_zero, add_zero]
  refine ⟨-c, fun t ht => ?_⟩
  have e := ip_unique l.1 (l.2 _ l.1 a) t ht
  linarith

end ProjectiveMomentLifting.Cyclic
