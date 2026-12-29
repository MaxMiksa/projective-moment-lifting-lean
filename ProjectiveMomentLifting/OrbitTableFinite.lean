import ProjectiveMomentLifting.OrbitTableCore

namespace ProjectiveMomentLifting.Orbit

structure Certificate (c : Params) : Prop where
  valid : c.valid = true
  covered : Covered c 0 (4*c.k)

def Residue (c : Params) (z : Nat) := ∃ i, i < 4*c.k ∧ z = c.z i

def Image (c : Params) (q : Point) :=
  ∃ i w, i < 4*c.k ∧ row c i w = true ∧ q ∈ images c.p (c.z i) w

variable {c : Params}

theorem Certificate.bounds (h : Certificate c) : 4 < c.p ∧ 0 < c.k ∧ 4^c.k%c.p = 1 := by
  have hv := h.valid
  simp only [Params.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1.1.1.1.1, hv.1.1.1.1.1.2, hv.2⟩

theorem Certificate.index (h : Certificate c) {i : Nat} (hi : i < 4*c.k) :
    c.z i ≠ 0 ∧ code c (c.z i) = i ∧ (c.pairing = true ∨ test c.guardZ (c.z i) = true) := by
  obtain ⟨w,hw⟩ := h.covered i (Nat.zero_le _) hi
  simp only [row, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.or_eq_true] at hw
  exact ⟨hw.1.1.1.1,hw.1.1.1.2,hw.1.1.2⟩

theorem Certificate.injective (h : Certificate c) :
    Function.Injective (fun i : Fin (4*c.k) => c.z i.val) := by
  intro i j e
  exact Fin.ext ((h.index i.isLt).2.1.symm.trans
    ((congrArg (code c) e).trans (h.index j.isLt).2.1))

theorem Certificate.reduce (h : Certificate c) (s n : Nat) (hs : s < 4) :
    Residue c (c.seed s * 4^n % c.p) := by
  obtain ⟨_,hk,hp⟩ := h.bounds
  have hl := Nat.mod_lt n hk
  refine ⟨n%c.k+c.k*s, ?_, ?_⟩
  · have hh := Nat.mul_le_mul_left c.k (show s+1 ≤ 4 by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  unfold Params.z
  rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hl, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_mod]
  apply Nat.ModEq.mul_left
  have eq : 4^n = 4^(n%c.k) * (4^c.k)^(n/c.k) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [eq]
  have hp' : 4^c.k ≡ 1 [MOD c.p] := by
    have h4 := h.bounds.1
    exact hp.trans (Nat.mod_eq_of_lt (show 1 < c.p by omega)).symm
  simpa using (hp'.pow (n/c.k)).mul_left (4^(n%c.k))

theorem scan_safe {qs : List Point} {ns : List Nat} {q : Point}
    (h : scan c qs ns = true) (hq : q ∈ qs) : ∃ n, safe c q n = true := by
  induction qs generalizing ns with
  | nil => simp at hq
  | cons a l ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hq with rfl|hm
    · exact ⟨_,h.1⟩
    exact ih h.2 hm

theorem Image.checked {q : Point} (hq : Image c q) : ∃ n, safe c q n = true := by
  obtain ⟨i,w,_,hw,hm⟩ := hq
  exact scan_safe (ns := w.norms) (by
    simp only [row,Bool.and_eq_true] at hw
    exact hw.2) hm

structure Check (c : Params) (q : Point) (n : Nat) : Prop where
  src : canonical c.p q = true
  dst : canonical c.p (target c q n) = true
  pos : inside c q = true
  neg : inside c (target c q n) = false
  miss : curve c.p (target c q n).1 (target c q n).2 = false
  inv : c.pairing = true → mul c.p q.2 (scale c.p n (bar c.p q.2)) = emb 1
  skip : c.pairing = false → test c.guardZ q.1.1 = false

theorem Image.check {q : Point} (hq : Image c q) : ∃ n, Check c q n := by
  obtain ⟨n,hn⟩ := hq.checked
  refine ⟨n, ?_⟩
  simp only [safe,Bool.and_eq_true,Bool.not_eq_true'] at hn
  exact ⟨hn.1.1.1.1.1, hn.1.1.1.1.2, hn.1.1.1.2, hn.1.1.2, hn.1.2,
    fun e => by simpa [e] using hn.2, fun e => by simpa [e] using hn.2⟩

theorem Check.exclude {q : Point} {n : Nat} (h : Check c q n) :
    ¬Image c (target c q n) := by
  intro hi
  obtain ⟨_,he⟩ := hi.check
  exact Bool.false_ne_true (h.neg.symm.trans he.pos)

theorem Check.cascade {q : Point} {n : Nat} (h : Check c q n)
    (hc : Certificate c) (e : c.pairing = false) : ¬Residue c q.1.1 := by
  rintro ⟨i,hi,he⟩
  have hm := (hc.index hi).2.2.resolve_left (by simp [e])
  rw [← he, h.skip e] at hm
  contradiction

theorem nine (p z : Nat) (w : Witness) : (images p z w).length = 9 := rfl

end ProjectiveMomentLifting.Orbit
