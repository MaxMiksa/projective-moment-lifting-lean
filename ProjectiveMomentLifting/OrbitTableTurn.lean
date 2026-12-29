import ProjectiveMomentLifting.OrbitTableExclude
import Mathlib.Tactic.LinearCombination

namespace ProjectiveMomentLifting.Orbit

variable {R : Type*} [CommRing R]

def Turn (z w x y : R) : Prop :=
  (x = w ∧ y = z) ∨ ((4*x-(w+3*z))^2 = 12*z*w ∧ y = w+z-x)

def Propagation (z x y : R) : Prop :=
  ∃ v w, (v = 2+3*z ∨ (1+v)^2 = 3*z*v) ∧ w*v = (1+z)^2 ∧ Turn z w x y

variable {F : Type*} [Field F] {c : Params} [CharP F c.p] {d x y : F}

theorem Arithmetic.half (h : Arithmetic c) :
    (2 : F) * ↑((c.p+1)/2) = 1 := by
  have he : 2*((c.p+1)/2) = c.p+1 := by have := h.parity; omega
  have hh := congrArg (Nat.cast : Nat → F) he
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,CharP.cast_eq_zero F c.p,
    zero_add] using hh

theorem Arithmetic.quarter (h : Arithmetic c) :
    (4 : F) * ↑((3*c.p+1)/4) = 1 := by
  have he : 4*((3*c.p+1)/4) = 3*c.p+1 := by have := h.parity; omega
  have hh := congrArg (Nat.cast : Nat → F) he
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,CharP.cast_eq_zero F c.p,
    mul_zero,zero_add] using hh

theorem Arithmetic.rotation (h : Arithmetic c) (d : F) (z : Nat) (w r : Q)
    (hx : 4*x = val d w + 3*(z:F) + 2*val d r) (hy : y = val d w + z - x) :
    val d (rotated c.p z w r).1 = x ∧ val d (rotated c.p z w r).2 = y := by
  have hp : 0 < c.p := by have := h.large; omega
  unfold rotated
  dsimp only
  have he : val d (scale c.p ((3*c.p+1)/4) (add c.p (add c.p w (emb (3*z)))
      (scale c.p 2 r))) = x := by
    rw [val_scale,val_add,val_add,val_emb,val_scale]
    push_cast
    rw [← hx,← mul_assoc,mul_comm _ (4:F),h.quarter,one_mul]
  refine ⟨he,?_⟩
  rw [val_add,val_add,val_emb,val_neg (bscale hp _ _),he,hy,sub_eq_add_neg]

theorem Arithmetic.triples (h : Arithmetic c) (d : F) (z : Nat) (w r : Q)
    (hr : bounded c.p r = true) (he : val d r ^ 2 = 3*(z:F)*val d w)
    (ht : Turn (z:F) (val d w) x y) :
    ∃ q ∈ triple c.p z w r, val d q.1 = x ∧ val d q.2 = y := by
  rcases ht with ⟨rfl,rfl⟩|⟨hx,hy⟩
  · exact ⟨(w,emb z),by simp [triple],rfl,val_emb z⟩
  have eq : (4*x-(val d w+3*(z:F)))^2 = (2*val d r)^2 := by
    rw [hx,mul_pow,he]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact ⟨rotated c.p z w r,by simp [triple],h.rotation d z w r (by
      linear_combination e) hy⟩
  exact ⟨rotated c.p z w (neg c.p r),by simp [triple],h.rotation d z w _ (by
    rw [val_neg hr]; linear_combination e) hy⟩

theorem Arithmetic.branchB (h : Arithmetic c) (d : F) (z : Nat) (r : Q)
    (hr : bounded c.p r = true) (v w : F)
    (hv : (1+v)^2 = 3*(z:F)*v) (hw : w*v = (1+(z:F))^2)
    (ht : Turn (z:F) w x y) (he : 2*v-(3*(z:F)-2) = val d r) :
    ∃ q ∈ bTriple c.p z r, val d q.1 = x ∧ val d q.2 = y := by
  have hp : 4 < c.p := h.bounds.1
  let u := scale c.p ((c.p+1)/2) (add c.p (emb (3*z+c.p-2)) (neg c.p r))
  have hu : val d u = 3*(z:F)-2-v := by
    unfold u
    rw [val_scale,val_add,val_emb,val_neg hr,Nat.cast_sub (by omega),Nat.cast_add,
      CharP.cast_eq_zero F c.p,← he]
    push_cast
    linear_combination (3*(z:F)-2-v) * (h.half (F := F))
  have hvu : v * val d u = 1 := by rw [hu]; linear_combination -hv
  have hw' : val d (scale c.p ((1+z)^2) u) = w := by
    rw [val_scale]
    push_cast
    rw [← hw,mul_assoc,hvu,mul_one]
  apply h.triples d z _ _ (bscale (by omega) _ _)
  · rw [hw',val_scale,val_add,val_emb]
    push_cast
    have hc : (1+val d u)^2 = 3*(z:F)*val d u := by
      rw [hu]
      linear_combination hv
    rw [mul_pow,hc,← hw]
    linear_combination (3*(z:F)*w) * hvu
  · rw [hw']
    exact ht

end ProjectiveMomentLifting.Orbit
