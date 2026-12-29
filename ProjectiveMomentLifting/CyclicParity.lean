import ProjectiveMomentLifting.CyclicRadial

noncomputable section
open Real Set
namespace ProjectiveMomentLifting.Cyclic

def ip (f g : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f (x^2) * g (x^2)

def Ann (n : ℕ) (f : ℝ → ℝ) := ∀ i < n, ip f (fun t => t^i) = 0

def Low (n : ℕ) (f : ℝ → ℝ) := Continuous f ∧
  ∀ g, Continuous g → Ann n g → ip g f = 0

variable {n m : ℕ} {f g : ℝ → ℝ}

theorem ip_add (hf : Continuous f) (hg : Continuous g) {h : ℝ → ℝ} (hh : Continuous h) :
    ip f (fun t => g t + h t) = ip f g + ip f h := by
  simp only [ip, mul_add]
  exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem ip_sym (f g : ℝ → ℝ) : ip f g = ip g f := by simp only [ip, mul_comm (f _)]

theorem ip_smul (f g : ℝ → ℝ) (c : ℝ) :
    ip f (fun t => c*g t) = c * ip f g := by
  simp only [ip, mul_left_comm (f _) c, intervalIntegral.integral_const_mul]

theorem low_constant (c : ℝ) : Low (n+1) (fun _ => c) := by
  refine ⟨continuous_const, fun g _ h => ?_⟩
  have e := h 0 (by omega)
  simp only [ip, pow_zero, mul_one] at e
  simp only [ip, intervalIntegral.integral_mul_const, e, zero_mul]

theorem low_zero : Low n (fun _ => 0) := ⟨continuous_const, by simp [ip]⟩

theorem Low.mono (h : Low n f) (he : n ≤ m) : Low m f :=
  ⟨h.1, fun g cg hg => h.2 g cg fun i hi => hg i (lt_of_lt_of_le hi he)⟩

theorem Low.add (a : Low n f) (b : Low n g) : Low n (fun t => f t + g t) := by
  refine ⟨a.1.add b.1, fun u cu hu => ?_⟩
  rw [ip_add cu a.1 b.1, a.2 _ cu hu, b.2 _ cu hu, add_zero]

theorem Low.smul (a : Low n f) (c : ℝ) : Low n (fun t => c * f t) := by
  refine ⟨continuous_const.mul a.1, fun u cu hu => ?_⟩
  rw [ip_smul, a.2 _ cu hu, mul_zero]

theorem Low.shift (a : Low n f) : Low (n+1) (fun t => t*f t) := by
  refine ⟨continuous_id'.mul a.1, fun u cu hu => ?_⟩
  have h : Ann n (fun t => u t * t) := by
    intro i hi
    have e := hu (i+1) (by omega)
    simpa only [ip, pow_succ', mul_assoc] using e
  simpa only [ip, mul_assoc] using a.2 _ (cu.mul continuous_id') h

theorem Low.compl (a : Low n f) : Low (n+1) (fun t => (1-t)*f t) := by
  convert (a.mono (Nat.le_succ n)).add (a.shift.smul (-1)) using 1
  funext t
  ring

theorem low_ev (p : List ℤ) : Low p.length (fun t => ev t p) := by
  induction p with
  | nil => exact low_zero
  | cons c p ih => exact (low_constant c).add ih.shift

def lat (a b t : ℝ) := (√t*a + √(1-t)*b)^2

theorem decomposition (p : List ℤ) (a b : ℝ) :
    ∃ f g, Low p.length f ∧ Low (p.length-1) g ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ v : ℝ, v^2 = b^2 →
        ev (lat a v t) p = f t + √t*√(1-t)*v*g t := by
  induction p with
  | nil => exact ⟨_,_,low_zero,low_zero,by simp [ev]⟩
  | cons c p ih =>
    obtain ⟨f,g,hf,hg,h⟩ := ih
    have l {k : ℕ} {u : ℝ → ℝ} (hu : Low k u) :
        Low (k+1) (fun t => (t*a^2 + (1-t)*b^2)*u t) := by
      convert (hu.shift.smul (a^2)).add (hu.compl.smul (b^2)) using 1
      funext t
      ring
    by_cases hp : p = []
    · subst p
      exact ⟨_,_,low_constant c,low_zero,by simp [ev]⟩
    have hn : 0 < p.length := List.length_pos_of_ne_nil hp
    rw [List.length_cons, Nat.add_sub_cancel]
    refine ⟨_,_,(low_constant c).add ((l hf).add
      ((hg.compl.shift.smul (2*a*b^2)).mono (by omega))),
      ((l hg).mono (by omega)).add (hf.smul (2*a)), ?_⟩
    intro t ht v hv
    rw [ev, h t ht v hv]
    have ht1 := Real.sq_sqrt ht.1
    have ht2 := Real.sq_sqrt (sub_nonneg.mpr ht.2)
    unfold lat
    ring_nf
    simp only [ht1, ht2, hv, show v^3 = v*b^2 by rw [pow_succ', hv],
      show (√t)^3 = √t*t by rw [pow_succ', ht1],
      show (√(1-t))^3 = √(1-t)*(1-t) by rw [pow_succ', ht2]]
    ring

end ProjectiveMomentLifting.Cyclic
