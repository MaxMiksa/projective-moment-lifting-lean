import ProjectiveMomentLifting.OrbitTableField

namespace ProjectiveMomentLifting.Orbit

variable {F : Type*} [Field F] {d x y : F} {c : Params}

def Hit (c : Params) (d x y : F) :=
  ∃ q, Image c q ∧ val d q.1 = x ∧ val d q.2 = y

def Chain (c : Params) (x : F) := ∃ z, Residue c z ∧ (z : F) = x

variable [CharP F c.p]

theorem Arithmetic.excludes (h : Arithmetic c) (hd : d^2 = 5) {q : Point} {n : Nat}
    (hc : Check c q n) :
    let t := target c q n
    ¬Curve (val d t.1) (val d t.2) ∧ ¬Hit c d (val d t.1) (val d t.2) := by
  let t := target c q n
  have hp : 0 < c.p := by have := h.large; omega
  have ht : bounded c.p t.1 = true ∧ bounded c.p t.2 = true :=
    Bool.and_eq_true _ _ |>.mp hc.dst
  constructor
  · have hm : curve c.p t.1 t.2 = false := hc.miss
    intro e
    apply Bool.false_ne_true
    rw [← hm,curve,Bool.or_eq_true]
    rcases e with e|e
    · left
      apply beq_iff_eq.mpr
      apply h.unique hd ht.2 (badd hp _ _)
      rw [val_add,val_emb,val_scale]
      push_cast
      exact e
    · right
      apply beq_iff_eq.mpr
      apply h.unique hd (bmul hp _ _) (bscale hp _ _)
      rw [val_mul hd,val_add,val_emb,val_scale,val_mul hd]
      push_cast
      simpa only [pow_two,mul_assoc] using e
  · rintro ⟨u,hu,hx,hy⟩
    obtain ⟨m,hc'⟩ := hu.check
    have hb := hc'.src
    rw [canonical,Bool.and_eq_true] at hb
    have eq : u = t := Prod.ext (h.unique hd hb.1 ht.1 hx) (h.unique hd hb.2 ht.2 hy)
    exact hc.exclude (eq ▸ hu : Image c t)

theorem Arithmetic.opposite (h : Arithmetic c) (hd : d^2 = 5)
    (e : c.pairing = false) (hi : Hit c d x y) :
    ¬Curve y x ∧ ¬Hit c d y x ∧ ¬Chain c x := by
  obtain ⟨q,hq,rfl,rfl⟩ := hi
  obtain ⟨n,hc⟩ := hq.check
  have hm := h.excludes hd hc
  simp only [target,e,Bool.false_eq_true,if_false] at hm
  refine ⟨hm.1,hm.2,?_⟩
  rintro ⟨z,hz,he⟩
  have hb := hc.src
  rw [canonical,Bool.and_eq_true] at hb
  have hp : 0 < c.p := by have := h.large; omega
  have hz' : z < c.p := by
    obtain ⟨i,_,rfl⟩ := hz
    exact Nat.mod_lt _ hp
  have eq : emb z = q.1 :=
    h.unique hd (by simp [bounded,emb,hz',hp]) hb.1 ((val_emb z).trans he)
  exact hc.cascade h.toCertificate e (by rw [← eq]; exact hz)

theorem Arithmetic.partner (h : Arithmetic c) (hd : d^2 = 5)
    (e : c.pairing = true) (hi : Hit c d x y) :
    y ≠ 0 ∧ ¬Curve x ((1+x)^2/y) ∧ ¬Hit c d x ((1+x)^2/y) := by
  obtain ⟨q,hq,rfl,rfl⟩ := hi
  obtain ⟨n,hc⟩ := hq.check
  have he := congrArg (val d) (hc.inv e)
  rw [val_mul hd,val_emb,Nat.cast_one] at he
  have hm := h.excludes hd hc
  have hi' := eq_inv_of_mul_eq_one_right he
  refine ⟨left_ne_zero_of_mul_eq_one he,?_⟩
  simpa only [target,e,if_true,val_mul hd,val_square hd,val_add,val_emb,Nat.cast_one,
    hi',div_eq_mul_inv] using hm

theorem Arithmetic.infinite (h : Arithmetic c) (i n : Nat) (hi : i < 4) :
    Chain c ((c.seed i : F)*4^n) := by
  refine ⟨_,h.reduce i n hi,?_⟩
  rw [← CharP.cast_eq_mod F c.p]
  push_cast
  rfl

end ProjectiveMomentLifting.Orbit
