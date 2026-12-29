import ProjectiveMomentLifting.OrbitTableFinite
import ProjectiveMomentLifting.OrbitTablePrime
import Mathlib.FieldTheory.Finite.Basic

namespace ProjectiveMomentLifting.Orbit

structure Arithmetic (c : Params) : Prop extends Certificate c where
  large : 5 < c.p
  prime : c.p.Prime
  parity : c.p % 4 = 1
  euler : power c.p 5 48 ((c.p-1)/2) % c.p ≠ 1 % c.p
  small : (c.p-1)/2 < 2^48

variable {F : Type*} [Field F] {p : Nat} {d : F}

def val (d : F) (x : Q) : F := x.1 + x.2*d

def Curve (x y : F) := y = 2+3*x ∨ (1+y)^2 = 3*x*y

theorem val_emb (n : Nat) : val d (emb n) = n := by simp [val,emb]

variable [CharP F p]

theorem val_add (x y : Q) : val d (add p x y) = val d x + val d y := by
  simp only [val,add,← CharP.cast_eq_mod F p,Nat.cast_add]
  ring

theorem val_scale (n : Nat) (x : Q) : val d (scale p n x) = n * val d x := by
  simp only [val,scale,← CharP.cast_eq_mod F p,Nat.cast_mul]
  ring

theorem val_mul (hd : d^2 = 5) (x y : Q) : val d (mul p x y) = val d x * val d y := by
  simp only [val,mul,← CharP.cast_eq_mod F p,Nat.cast_mul,Nat.cast_add, Nat.cast_ofNat]
  ring_nf
  rw [hd]

theorem val_square (hd : d^2 = 5) (x : Q) : val d (square p x) = val d x ^ 2 := by
  rw [square,val_mul hd,pow_two]

theorem val_neg {x : Q} (hx : bounded p x = true) : val d (neg p x) = -val d x := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at hx
  simp only [val,neg,← CharP.cast_eq_mod F p,Nat.cast_sub hx.1.le,Nat.cast_sub hx.2.le,
    CharP.cast_eq_zero F p]
  ring

theorem bmul (hp : 0 < p) (x y : Q) : bounded p (mul p x y) = true := by
  simp [bounded,mul,Nat.mod_lt _ hp]

theorem bscale (hp : 0 < p) (n : Nat) (x : Q) : bounded p (scale p n x) = true := by
  simp [bounded,scale,Nat.mod_lt _ hp]

theorem badd (hp : 0 < p) (x y : Q) : bounded p (add p x y) = true := by
  simp [bounded,add,Nat.mod_lt _ hp]

theorem bneg (hp : 0 < p) (x : Q) : bounded p (neg p x) = true := by
  simp [bounded,neg,Nat.mod_lt _ hp]

variable {c : Params}

theorem Arithmetic.noRoot (h : Arithmetic c) (x : ZMod c.p) : x^2 ≠ 5 := by
  letI : Fact (Nat.Prime c.p) := ⟨h.prime⟩
  have hn := power_ne h.small h.euler
  norm_num only [Nat.cast_ofNat] at hn
  intro e
  have hp := h.bounds.1
  have hx : x ≠ 0 := by
    intro he
    have hh := h.prime
    have h5 : c.p ≠ 5 := ne_of_gt h.large
    rw [he,zero_pow (by decide)] at e
    have he' : ((5 : Nat) : ZMod c.p) = 0 := by norm_num; exact e.symm
    have := (CharP.cast_eq_zero_iff (ZMod c.p) c.p 5).mp he'
    exact h5 ((Nat.prime_dvd_prime_iff_eq hh (by decide)).mp this)
  apply hn
  rw [← e, ← pow_mul, show 2*((c.p-1)/2) = c.p-1 by have := h.parity; omega]
  exact ZMod.pow_card_sub_one_eq_one hx

variable [CharP F c.p]

theorem Arithmetic.unique (h : Arithmetic c) (hd : d^2 = 5) {x y : Q}
    (hx : bounded c.p x = true) (hy : bounded c.p y = true)
    (e : val d x = val d y) : x = y := by
  letI : Fact (Nat.Prime c.p) := ⟨h.prime⟩
  let f := ZMod.castHom (dvd_refl c.p) F
  let a : ZMod c.p := (x.1 : ZMod c.p) - y.1
  let b : ZMod c.p := (y.2 : ZMod c.p) - x.2
  have hab : f a = f b * d := by
    simp only [a,b,map_sub,map_natCast]
    unfold val at e
    rw [sub_mul,sub_eq_sub_iff_add_eq_add]
    rw [add_comm (↑y.2 * d)]
    exact e
  have hb : b = 0 := by
    classical
    by_contra hn
    apply h.noRoot (a/b)
    apply f.injective
    rw [map_pow,map_div₀,hab,mul_div_cancel_left₀ _ ((map_ne_zero_iff f f.injective).mpr hn),hd,map_ofNat]
  have ha : a = 0 := f.injective (by rw [hab,hb,map_zero,zero_mul])
  simp only [a,b,sub_eq_zero,ZMod.natCast_eq_natCast_iff,Nat.ModEq] at ha hb
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at hx hy
  rw [Nat.mod_eq_of_lt hx.1,Nat.mod_eq_of_lt hy.1] at ha
  rw [Nat.mod_eq_of_lt hy.2,Nat.mod_eq_of_lt hx.2] at hb
  exact Prod.ext ha hb.symm

end ProjectiveMomentLifting.Orbit
