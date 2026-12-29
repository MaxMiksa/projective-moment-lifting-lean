import ProjectiveMomentLifting.Curves
import ProjectiveMomentLifting.OrbitChecks

/-! Transfer of collisions to residue fields. The choices of places for
the two certificates need not agree. -/
noncomputable section
namespace ProjectiveMomentLifting.Residues
open Orbit Curves Real

structure Place (c : Params) (F : Type*) [Field F] where
  d : F
  hd : d^2 = 5
  good : ℝ → Prop
  ev : ℝ → F
  nat : ∀ n : ℕ, good n
  cast : ∀ n : ℕ, ev n = n
  add : ∀ {x y}, good x → good y → good (x+y)
  mul : ∀ {x y}, good x → good y → good (x*y)
  sub : ∀ {x y}, good x → good y → good (x-y)
  plus : ∀ {x y}, good x → good y → ev (x+y) = ev x + ev y
  times : ∀ {x y}, good x → good y → ev (x*y) = ev x * ev y
  minus : ∀ {x y}, good x → good y → ev (x-y) = ev x - ev y
  invert : ∀ {x}, good x → ev x ≠ 0 → good x⁻¹
  square : ∀ {x}, good (x^2) → good x
  seed : ∀ s ∈ seeds, good s ∧ ∃ i < 4, ev s = c.seed i

namespace Place
variable {c : Params} {F : Type*} [Field F] (r : Place c F)
    {x y z v w : ℝ}

theorem pow (hx : r.good x) (n : ℕ) : r.good (x^n) ∧ r.ev (x^n) = r.ev x ^ n := by
  induction n with
  | zero => simpa using And.intro (r.nat 1) (r.cast 1)
  | succ n ih =>
    rw [pow_succ,pow_succ,r.times ih.1 hx,ih.2]
    exact ⟨r.mul ih.1 hx,rfl⟩

theorem one : r.good 1 := by simpa using r.nat 1
theorem two : r.good 2 := by simpa using r.nat 2
theorem three : r.good 3 := by simpa using r.nat 3
theorem four : r.good 4 := by simpa using r.nat 4
theorem ei : r.ev 1 = 1 := by simpa using r.cast 1
theorem et : r.ev 2 = 2 := by simpa using r.cast 2
theorem eh : r.ev 3 = 3 := by simpa using r.cast 3
theorem ef : r.ev 4 = 4 := by simpa using r.cast 4

theorem inverse (hx : r.good x) (hn : r.ev x ≠ 0) : r.ev x⁻¹ = (r.ev x)⁻¹ := by
  have hne : x ≠ 0 := by
    intro h
    apply hn
    rw [h]
    simpa using r.cast 0
  apply eq_inv_of_mul_eq_one_right
  rw [← r.times hx (r.invert hx hn),mul_inv_cancel₀ hne,r.ei]

theorem divide (hx : r.good x) (hy : r.good y) (hn : r.ev y ≠ 0) :
    r.good (x/y) ∧ r.ev (x/y) = r.ev x / r.ev y := by
  rw [div_eq_mul_inv,div_eq_mul_inv,r.times hx (r.invert hy hn),r.inverse hy hn]
  exact ⟨r.mul hx (r.invert hy hn),rfl⟩

theorem curve (hx : r.good x) (hy : r.good y) (h : C x y) : Curve (r.ev x) (r.ev y) := by
  rcases h with he|he
  · left
    rw [he,r.plus r.two (r.mul r.three hx),r.times r.three hx,r.et,r.eh]
  · right
    have hh := congrArg r.ev he
    rw [(r.pow (r.add r.one hy) 2).2,r.plus r.one hy,r.ei,r.times (r.mul r.three hx) hy,
      r.times r.three hx,r.eh] at hh
    exact hh

variable [CharP F c.p] (a : Arithmetic c)
include a

theorem chain (hz : Z z) : r.good z ∧ Chain c (r.ev z) := by
  obtain ⟨n,s,hs,rfl⟩ := hz
  obtain ⟨hs,i,hi,he⟩ := r.seed s hs
  have h := r.pow r.four n
  refine ⟨r.mul h.1 hs,?_⟩
  rw [r.times h.1 hs,h.2,r.ef,he,mul_comm]
  exact a.infinite i n hi

theorem vertical (hz : Z z) (hc : C z v) : r.good v ∧ r.ev v ≠ 0 ∧ 0 < v := by
  obtain ⟨h,hh⟩ := r.chain a hz
  have hp := Z_ge hz
  rcases hc with rfl|he
  · refine ⟨r.add r.two (r.mul r.three h),?_,by linarith⟩
    rw [r.plus r.two (r.mul r.three h),r.times r.three h,r.et,r.eh]
    exact a.denominator hh
  · have hv : r.good v := by
      have e : (2*v-(3*z-2))^2 = 3*z*(3*z-4) := by linear_combination 4*he
      have hi : r.good (2*v-(3*z-2)) := by
        apply r.square
        rw [e]
        exact r.mul (r.mul r.three h) (r.sub (r.mul r.three h) r.four)
      have hj := r.add hi (r.sub (r.mul r.three h) r.two)
      rw [sub_add_cancel] at hj
      have ht : r.ev 2 ≠ 0 := by
        rw [r.et]
        exact left_ne_zero_of_mul_eq_one (a.half (F := F))
      have hm := (r.divide hj r.two ht).1
      rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hm
    refine ⟨hv,?_,?_⟩
    · intro he'
      have e := congrArg r.ev he
      rw [(r.pow (r.add r.one hv) 2).2,r.plus r.one hv,r.ei,
        r.times (r.mul r.three h) hv,he'] at e
      simp at e
    · by_contra! hn
      have hv : v ≠ 0 := by intro h; rw [h] at he; norm_num at he
      nlinarith [mul_neg_of_pos_of_neg (show 0 < z by linarith) (lt_of_le_of_ne hn hv)]

theorem turns (hz : r.good z) (hw : r.good w) (hp : 0 < z) (hq : 0 < w)
    (h : orbit w z x y) :
    r.good x ∧ r.good y ∧ Turn (r.ev z) (r.ev w) (r.ev x) (r.ev y) := by
  rcases h with ⟨rfl,rfl⟩|⟨h,rfl⟩
  · exact ⟨hw,hz,Or.inl ⟨rfl,rfl⟩⟩
  have he : (4*x-(w+3*z))^2 = 12*z*w := by
    have hs := Real.sq_sqrt (show 0 ≤ 3*z*w by positivity)
    rcases h with rfl|rfl <;> linear_combination 4*hs
  have h₁ : r.good 12 := by simpa using r.nat 12
  have h₂ : r.ev 12 = 12 := by simpa using r.cast 12
  have hx : r.good x := by
    have hi : r.good (4*x-(w+3*z)) := r.square (he.symm ▸ r.mul (r.mul h₁ hz) hw)
    have hj := r.add hi (r.add hw (r.mul r.three hz))
    rw [sub_add_cancel] at hj
    have ht : r.ev 4 ≠ 0 := by
      rw [r.ef]
      exact left_ne_zero_of_mul_eq_one (a.quarter (F := F))
    have hm := (r.divide hj r.four ht).1
    rwa [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hm
  refine ⟨hx,r.sub (r.add hw hz) hx,Or.inr ⟨?_,?_⟩⟩
  · have hh := congrArg r.ev he
    rw [(r.pow (r.sub (r.mul r.four hx) (r.add hw (r.mul r.three hz))) 2).2,
      r.minus (r.mul r.four hx) (r.add hw (r.mul r.three hz)),r.times r.four hx,
      r.plus hw (r.mul r.three hz),r.times r.three hz,r.times (r.mul h₁ hz) hw,
      r.times h₁ hz,r.ef,r.eh,h₂] at hh
    exact hh
  · rw [r.minus (r.add hw hz) hx,r.plus hw hz]

theorem image (h : N x y) : r.good x ∧ r.good y ∧ Hit c r.d (r.ev x) (r.ev y) := by
  obtain ⟨z,v,hz,hc,ho⟩ := h
  obtain ⟨hv,hn,hp⟩ := r.vertical a hz hc
  obtain ⟨hg,hk⟩ := r.chain a hz
  have hz' : 0 < z := by linarith [Z_ge hz]
  obtain ⟨hw,he⟩ := r.divide (r.pow (r.add r.one hg) 2).1 hv hn
  obtain ⟨hx,hy,ht⟩ := r.turns a hg hw hz' (T_pos hz' hp) ho
  refine ⟨hx,hy,a.enumerate r.hd hk ⟨r.ev v,_,r.curve hg hv hc,?_,ht⟩⟩
  rw [he,(r.pow (r.add r.one hg) 2).2,r.plus r.one hg,r.ei,div_mul_cancel₀ _ hn]

include r

theorem opposite (e : c.pairing = false) (h : N x y) : ¬ (C y x ∨ N y x) ∧ ¬ Z x := by
  obtain ⟨hx,hy,hi⟩ := r.image a h
  obtain ⟨hc,hn,hz⟩ := a.opposite r.hd e hi
  exact ⟨fun hh => hh.elim (fun k => hc (r.curve hy hx k))
    (fun k => hn (r.image a k).2.2),fun k => hz (r.chain a k).2⟩

theorem partner (e : c.pairing = true) (h : N x y) : ¬ (C x (T x y) ∨ N x (T x y)) := by
  obtain ⟨hx,hy,hi⟩ := r.image a h
  obtain ⟨hm,hc,hn⟩ := a.partner r.hd e hi
  have hh : r.good (T x y) ∧ r.ev (T x y) = (1+r.ev x)^2/r.ev y := by
    have ht := r.divide (r.pow (r.add r.one hx) 2).1 hy hm
    rw [(r.pow (r.add r.one hx) 2).2,r.plus r.one hx,r.ei] at ht
    exact ht
  rw [← hh.2] at hc hn
  exact fun k => k.elim (fun l => hc (r.curve hx hh.1 l)) (fun l => hn (r.image a l).2.2)

end Place

theorem exclusions {F K : Type*} [Field F] [Field K]
    [CharP F c49.p] [CharP K c76.p] (a : Place c49 F) (b : Place c76 K) : Exclusions where
  swap h := (a.opposite arithmetic49 rfl h).1
  chain h := (a.opposite arithmetic49 rfl h).2
  partner h := b.partner arithmetic76 rfl h

end ProjectiveMomentLifting.Residues
