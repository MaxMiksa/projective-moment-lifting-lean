import ProjectiveMomentLifting.Tetrahedron
import ProjectiveMomentLifting.Extrema

/-! A Borel tetrahedral test on the three-dimensional zero-sum plane.
Columns are scaled to squared length four, so the off-diagonal entries
of the row Gram matrix are minus one.

The zero-score case on a coordinate line is detected by a single special
entry, rather than by quantification over completions of the column.
Every triple on the coordinate lines passes this test in all three slots.
For triples through an axis the complementary entries exchange the special
and blue conditions. This description uses only finite Boolean combinations
of Borel tests on the ray projector. -/

noncomputable section
namespace ProjectiveMomentLifting.TetraTest
open Tetrahedron Simplex
open scoped ComplexConjugate InnerProductSpace Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {K : Type*} [RCLike K]

abbrev Vec (K : Type*) := I → K
abbrev Mat (K : Type*) := I → I → K

def proj (x : Vec K) : Mat K := fun i j => x i * conj (x j)
def gramEntry (K : Type*) [RCLike K] (i j : I) : K := if i = j then 3 else -1

def Axis (P : Mat K) := ∃ i, ∀ k, P k i = gramEntry K k i
def Line (P : Mat K) := ∃ i, P i i = 0
def Special (P : Mat K) := ∃ i j, i ≠ j ∧ P i j = -1
def Blue (P : Mat K) := ∃ p : Equiv.Perm I, ∀ i k,
  ev K weight * P (p i) (p k) = ev K (beta i) * ev K (beta k)
def Wing (P : Mat K) := ∃ (p : Equiv.Perm I) (j : Fin 3), ∀ i,
  ev K weight * P (p i) (p j.succ) = ev K (wing j i)

def score (P : Mat K) : ℝ :=
  if Axis P then 8 else
  if Line P then (if Special P then 0 else if Blue P then -2 else -1)
  else if Wing P then 3 else if Special P then 2 else 1

def valOf (x : Vec K) : ℝ := score (proj x)

structure UnitCol (x : Vec K) : Prop where
  centered : ∑ i, x i = 0
  length : ∑ i, proj x i i = 4

def Orth (x y : Vec K) := ∑ i, x i * conj (y i) = 0

structure Triple (x y z : Vec K) : Prop where
  first : UnitCol x
  second : UnitCol y
  third : UnitCol z
  xy : Orth x y
  yz : Orth y z
  zx : Orth z x
  rows : ∀ i j, proj x i j + proj y i j + proj z i j = gramEntry K i j

variable {x y z : Vec K}

theorem Orth.rev (h : Orth x y) : Orth y x := by
  have e := congrArg (starRingEnd K) h
  simp only [map_sum, map_mul, starRingEnd_self_apply, map_zero] at e
  simpa only [Orth, mul_comm] using e

theorem Triple.rot (h : Triple x y z) : Triple y z x :=
  ⟨h.second,h.third,h.first,h.yz,h.zx,h.xy,fun i j => by
    rw [← h.rows]; ring⟩

theorem Triple.swap (h : Triple x y z) : Triple y x z :=
  ⟨h.second,h.first,h.third,h.xy.rev,h.zx.rev,h.yz.rev,fun i j => by
    rw [← h.rows]; ring⟩

theorem diag_zero {i : I} : proj x i i = 0 ↔ x i = 0 := by
  simp [proj, map_eq_zero]

theorem line_iff : Line (proj x) ↔ ∃ i, x i = 0 := by
  simp only [Line, diag_zero]

theorem axis_not_line (h : Axis (proj x)) : ¬ Line (proj x) := by
  obtain ⟨i,h⟩ := h
  rintro ⟨k,hk⟩
  have e := h k
  rw [proj, diag_zero.mp hk, zero_mul, gramEntry] at e
  split at e <;> norm_num at e

theorem axis_orth {i : I} (h : ∀ k, proj x k i = gramEntry K k i)
    (hy : UnitCol y) (ho : Orth y x) : y i = 0 := by
  have e : ∑ k, y k * gramEntry K k i = 0 := by
    have t := congrArg (fun a => a * x i) ho
    -- Use the conjugate column of the axis.
    have u (k : I) : conj (x k) * x i = gramEntry K k i := by
      simpa [proj, gramEntry, apply_ite (starRingEnd K), map_ofNat] using
        congrArg (starRingEnd K) (h k)
    simp_rw [← u, ← mul_assoc, ← Finset.sum_mul]
    simpa using t
  have he (k : I) : y k * gramEntry K k i = (if i = k then 4*y k else 0) - y k := by
    by_cases hk : k = i
    · subst k; simp [gramEntry]; ring
    · simp [gramEntry,hk,Ne.symm hk]
  simp_rw [he] at e
  rw [Finset.sum_sub_distrib, hy.centered] at e
  simpa using e

theorem shared (h : Triple x y z) {i : I} (hx : x i = 0) (hy : y i = 0) :
    Axis (proj z) := by
  refine ⟨i, fun k => ?_⟩
  simpa [proj,hx,hy] using h.rows k i

theorem distinct_special (h : Triple x y z) (hx : Line (proj x)) (hy : Line (proj y))
    (hz : ¬ Axis (proj z)) : Special (proj z) := by
  obtain ⟨i,hi⟩ := line_iff.mp hx
  obtain ⟨j,hj⟩ := line_iff.mp hy
  have hij : i ≠ j := by
    rintro rfl
    exact hz (shared h hi hj)
  exact ⟨i,j,hij,by simpa [proj,hi,hj,gramEntry,hij] using h.rows i j⟩

theorem reorder_special (p : Equiv.Perm I) (h : Special (proj x)) :
    ∃ i j, i < j ∧ x (p j) * conj (x (p i)) = -1 := by
  obtain ⟨i,j,hn,he⟩ := h
  obtain ⟨i,rfl⟩ := p.surjective i
  obtain ⟨j,rfl⟩ := p.surjective j
  rcases lt_or_gt_of_ne (mt (congrArg p) hn) with hl | hl
  · refine ⟨i,j,hl,?_⟩
    simpa [proj,mul_comm] using congrArg (starRingEnd K) he
  · exact ⟨j,i,hl,he⟩

private theorem flip_entry {i j : I} (h : 3 * proj x i j = -1) :
    3 * proj x j i = -1 := by
  simpa [proj,map_ofNat,mul_comm] using congrArg (starRingEnd K) h

private theorem plus_root (hu : UnitCol x) (p : Equiv.Perm I)
    (hz : x (p 0) = 0) (hp : 3 * proj x (p 1) (p 2) = -1)
    (hr : 6 * proj x (p 1) (p 1) = 7 + 3 * radical K) : Blue (proj x) := by
  have hsum := (Equiv.sum_comp p x).trans hu.centered
  rw [Fin.sum_univ_four, hz, zero_add] at hsum
  have hc (i : I) : 6 * proj x (p i) (p 1) = ev K (beta i) := by
    rcases cases_four i with rfl | rfl | rfl | rfl
    · change 6 * proj x (p 0) (p 1) = ev K ⟨0,0⟩
      simp [hz,proj,ev]
    · change 6 * proj x (p 1) (p 1) = ev K ⟨7,3⟩
      norm_num [ev,hr]
    · change 6 * proj x (p 2) (p 1) = ev K ⟨-2,0⟩
      norm_num [ev]
      linear_combination 2 * flip_entry hp
    · change 6 * proj x (p 3) (p 1) = ev K ⟨-5,-3⟩
      norm_num [ev]
      have hf := flip_entry hp
      unfold proj at *
      linear_combination 6 * conj (x (p 1)) * hsum - hr - 2 * hf
  have hw : ev K weight = 36 * proj x (p 1) (p 1) := by
    norm_num [weight,ev]
    linear_combination -6 * hr
  refine ⟨p, fun i k => ?_⟩
  have hk := congrArg (starRingEnd K) (hc k)
  simp only [map_mul,map_ofNat,proj,starRingEnd_self_apply,ev_real] at hk
  rw [hw, ← hc i, ← hk]
  unfold proj
  ring

/-- A zero coordinate and a single off-diagonal entry determine the blue
ray. The other two squared moduli are the two roots of the same quadratic;
interchanging the coordinates selects the root with the positive radical. -/
theorem blue_of_entry (hu : UnitCol x) {i j k : I} (hz : x i = 0)
    (hn : j ≠ k) (hp : 3 * proj x j k = -1) : Blue (proj x) := by
  have hij : i ≠ j := by
    rintro rfl
    simp [proj,hz] at hp
  have hik : i ≠ k := by
    rintro rfl
    simp [proj,hz] at hp
  obtain ⟨p,ha,hb,hc⟩ := complete hij hik hn
  have hsum := (Equiv.sum_comp p x).trans hu.centered
  have hnorm := (Equiv.sum_comp p (fun a => proj x a a)).trans hu.length
  rw [Fin.sum_univ_four,ha,hb,hc,hz,zero_add] at hsum
  rw [Fin.sum_univ_four,ha,hb,hc,diag_zero.mpr hz,zero_add] at hnorm
  have ht : x (p 3) = -(x j + x k) := by linear_combination hsum
  have hs : 3 * (proj x j j + proj x k k) = 7 := by
    have hf := flip_entry hp
    unfold proj at hnorm hp hf ⊢
    rw [ht,map_neg,map_add] at hnorm
    linear_combination 3 / 2 * hnorm - 1 / 2 * hp - 1 / 2 * hf
  have hm : 9 * proj x j j * proj x k k = 1 := by
    have hf := flip_entry hp
    unfold proj at hp hf ⊢
    linear_combination 3 * x k * conj (x j) * hp - hf
  have hr : (6 * proj x j j - (7 + 3 * radical K)) *
      (6 * proj x k k - (7 + 3 * radical K)) = 0 := by
    linear_combination 4 * hm - 2 * (7 + 3 * radical K) * hs + 9 * radical_sq K
  rcases mul_eq_zero.mp hr with h | h
  · apply plus_root hu p
    · rwa [ha]
    · rwa [hb,hc]
    · rw [hb]; exact sub_eq_zero.mp h
  · obtain ⟨q,he,hf,hg⟩ := complete hik hij hn.symm
    apply plus_root hu q
    · rwa [he]
    · rw [hf,hg]; exact flip_entry hp
    · rw [hf]; exact sub_eq_zero.mp h

/-- Off the distinguished coordinate, the two complementary columns
have constant combined off-diagonal entry. -/
theorem complement_entry (h : Triple x y z) {i j k : I}
    (hi : ∀ t, proj x t i = gramEntry K t i) (hjk : j ≠ k)
    (hp : proj y j k ≠ 0) : 3 * proj y j k + 3 * proj z j k = -4 := by
  have hyi := axis_orth hi h.second h.xy.rev
  have hji : j ≠ i := by rintro rfl; simp [proj,hyi] at hp
  have hki : k ≠ i := by rintro rfl; simp [proj,hyi] at hp
  have hj := hi j
  have hk := congrArg (starRingEnd K) (hi k)
  have hii := hi i
  simp [gramEntry,hji,hki,proj] at hj hk hii
  have he : 3 * proj x j k = 1 := by
    unfold proj
    linear_combination x i * conj (x k) * hj - hk - x j * conj (x k) * hii
  have e := h.rows j k
  rw [gramEntry,if_neg hjk] at e
  linear_combination 3 * e - he

theorem partner (h : Triple x y z) (ha : Axis (proj x)) (hy : Special (proj y)) :
    Blue (proj z) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,k,hjk,hp⟩ := hy
  apply blue_of_entry h.third (axis_orth hi h.third h.zx) hjk
  have hn : proj y j k ≠ 0 := by rw [hp]; norm_num
  linear_combination complement_entry h hi hjk hn - 3 * hp

theorem blue_partner (h : Triple x y z) (ha : Axis (proj x)) (hy : Blue (proj y)) :
    Special (proj z) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨p,hp⟩ := hy
  have hjk : p 1 ≠ p 2 := fun e => (by decide : (1 : I) ≠ 2) (p.injective e)
  have he : 3 * proj y (p 1) (p 2) = -1 := by
    apply mul_left_cancel₀ (weight_ne K)
    have e : 3 * (ev K (beta 1) * ev K (beta 2)) = -ev K weight := by
      change 3 * (ev K ⟨7,3⟩ * ev K ⟨-2,0⟩) = -ev K ⟨42,18⟩
      norm_num [ev]
      ring
    linear_combination 3 * hp 1 2 + e
  have hn : proj y (p 1) (p 2) ≠ 0 := by intro hn; simp [hn] at he
  refine ⟨_,_,hjk,?_⟩
  linear_combination (complement_entry h hi hjk hn - he) / 3

theorem blue_not_special (hb : Blue (proj x)) : ¬ Special (proj x) := by
  obtain ⟨p,hp⟩ := hb
  rintro ⟨i,j,_,h⟩
  obtain ⟨i,rfl⟩ := p.surjective i
  obtain ⟨j,rfl⟩ := p.surjective j
  apply beta_not_red K i j
  rw [← hp, h]
  ring

def Along (x : Vec K) (p : Equiv.Perm I) (u : I → Quad) :=
  ∃ a : K, ∀ i, a * x (p i) = ev K (u i)

theorem blue_along (hb : Blue (proj x)) : ∃ p, Along x p beta := by
  obtain ⟨p,hp⟩ := hb
  have hn : ev K (beta 1) ≠ 0 := beta_ne K 0
  refine ⟨p, ev K weight * conj (x (p 1)) / ev K (beta 1), fun i => ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hn, ← hp]
  unfold proj
  ring

theorem wing_along (hw : Wing (proj x)) : ∃ p j, Along x p (wing j) := by
  obtain ⟨p,j,hp⟩ := hw
  refine ⟨p,j,ev K weight * conj (x (p j.succ)), fun i => ?_⟩
  rw [← hp]
  unfold proj
  ring

theorem wing_coordinates (h : Wing (proj x)) :
    (∀ i, x i ≠ 0) ∧ Function.Injective x := by
  obtain ⟨p,j,a,ha⟩ := wing_along h
  constructor
  · intro i
    obtain ⟨i,rfl⟩ := p.surjective i
    intro he
    apply wing_ne K j i
    rw [← ha,he,mul_zero]
  · intro i k he
    obtain ⟨i,rfl⟩ := p.surjective i
    obtain ⟨k,rfl⟩ := p.surjective k
    by_contra hn
    apply wing_diff K j (fun e => hn (congrArg p e))
    rw [← ha,← ha,he,sub_self]

theorem along_pair {p q : Equiv.Perm I} {u v : I → Quad} (ho : Orth x y)
    (ha : Along x p u) (hb : Along y q v)
    (hc : ∀ a b c d, pairCheck u v a b c d = true) : False := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  apply pair_ne K hc (p.trans q.symm)
  have e (i : I) : ev K (u i) * ev K (v ((p.trans q.symm) i)) =
      (a * conj b) * (x (p i) * conj (y (p i))) := by
    have h := congrArg (starRingEnd K) (hb (q.symm (p i)))
    simp only [map_mul,q.apply_symm_apply,ev_real] at h
    rw [Equiv.trans_apply, ← ha, ← h]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, Equiv.sum_comp p (fun i => x i * conj (y i)), show ∑ i, x i * conj (y i) = 0 from ho,
    mul_zero]

theorem no_blue_pair (ho : Orth x y) (hx : Blue (proj x)) (hy : Blue (proj y)) : False := by
  obtain ⟨_,ha⟩ := blue_along hx
  obtain ⟨_,hb⟩ := blue_along hy
  exact along_pair ho ha hb beta_check

theorem no_wing_pair (ho : Orth x y) (hx : Wing (proj x)) (hy : Wing (proj y)) : False := by
  obtain ⟨_,j,ha⟩ := wing_along hx
  obtain ⟨_,k,hb⟩ := wing_along hy
  exact along_pair ho ha hb (wing_check j k)

theorem blue_wing (h : Triple x y z) (hb : Blue (proj x)) (hl : Line (proj y))
    (hn : ¬ Axis (proj z)) : Wing (proj z) := by
  obtain ⟨p,hp⟩ := hb
  obtain ⟨i,hi⟩ := line_iff.mp hl
  obtain ⟨i,rfl⟩ := p.surjective i
  have hx : x (p 0) = 0 := by
    apply diag_zero.mp
    apply (mul_eq_zero.mp (show ev K weight * proj x (p 0) (p 0) = 0 by
      rw [hp]
      change ev K ⟨0,0⟩ * ev K ⟨0,0⟩ = _
      simp [ev])).resolve_left (weight_ne K)
  have hnz : i ≠ 0 := by
    rintro rfl
    exact hn (shared h hx hi)
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hnz
  refine ⟨p,j,fun k => ?_⟩
  have he := h.rows (p k) (p j.succ)
  rw [show proj y (p k) (p j.succ) = 0 by simp [proj,hi],add_zero] at he
  have hg : ev K (if k = j.succ then 3 else -1) = gramEntry K (p k) (p j.succ) := by
    rw [gramEntry]
    simp only [p.injective.eq_iff]
    split
    · change ev K ⟨3,0⟩ = _; norm_num [ev]
    · change ev K ⟨-1,0⟩ = _; norm_num [ev]
  rw [wing,ev_sub,ev_mul,ev_mul,hg]
  linear_combination ev K weight * he - hp k j.succ

theorem no_wing_special_pair (h : Triple x y z) (hw : Wing (proj x))
    (hy : Special (proj y)) (hz : Special (proj z)) : False := by
  obtain ⟨p,j,a,ha⟩ := wing_along hw
  obtain ⟨i,k,hik,hp⟩ := reorder_special p hy
  obtain ⟨q,h₀,h₁,h₂⟩ := sorted hik
  let w := wing j ∘ q
  let t := q.trans p
  have hc : checkSix w = true := ordered_check j q (by rwa [h₀,h₁]) h₂
  have ht (i : I) : a * x (t i) = ev K (w i) := ha (q i)
  have hu (i : I) : conj a * conj (x (t i)) = ev K (w i) := by
    simpa only [map_mul,ev_real] using congrArg (starRingEnd K) (ht i)
  have hn : ev K (dot w w) = a * conj a * 4 := by
    have e (i : I) : ev K (w i) * ev K (w i) = a * conj a * proj x (t i) (t i) := by
      calc
        _ = a * x (t i) * (conj a * conj (x (t i))) := by rw [ht,hu]
        _ = _ := by unfold proj; ring
    have he := congrArg (fun f : I → K => ∑ i, f i) (funext e)
    dsimp only at he
    rw [← Finset.mul_sum, Equiv.sum_comp t (fun i => proj x i i), h.first.length,
      Fin.sum_univ_four] at he
    simpa only [dot,ev_mul,ev_add] using he
  obtain ⟨l,m,hl,hm⟩ := reorder_special t hz
  apply no_common w hc (y ∘ t) _ _ _ _ hl
  · have hij : t l ≠ t m := fun e => (ne_of_lt hl) (t.injective e)
    have he := h.rows (t l) (t m)
    have hrev : proj z (t l) (t m) = -1 := by
      simpa [proj,mul_comm] using congrArg (starRingEnd K) hm
    rw [hrev,gramEntry,if_neg hij] at he
    rw [hn, ← ht l, ← hu m]
    simp only [Function.comp_apply]
    unfold proj at he
    linear_combination 4 * a * conj a * he
  · exact (Equiv.sum_comp t y).trans h.second.centered
  · simp only [Function.comp_apply, ← hu]
    have ho := (Equiv.sum_comp t (fun i => y i * conj (x i))).trans h.xy.rev
    rw [← mul_zero (conj a), ← ho, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · exact (Equiv.sum_comp t (fun i => proj y i i)).trans h.second.length
  · simpa [t,h₀,h₁] using hp

theorem on_line (h : Line (proj x)) :
    valOf x = if Special (proj x) then 0 else if Blue (proj x) then -2 else -1 := by
  have hn : ¬ Axis (proj x) := fun ha => axis_not_line ha h
  simp [valOf,score,h,hn]

theorem on_blue (h : Line (proj x)) (hb : Blue (proj x)) : valOf x = -2 := by
  rw [on_line h,if_neg (blue_not_special hb),if_pos hb]

theorem line_bounds (h : Line (proj x)) : -2 ≤ valOf x ∧ valOf x ≤ 0 := by
  rw [on_line h]
  split_ifs <;> norm_num

theorem plain_line (h : Line (proj x)) (hb : ¬ Blue (proj x)) : -1 ≤ valOf x := by
  rw [on_line h,if_neg hb]
  split <;> norm_num

theorem outside (a : ¬ Axis (proj x)) (l : ¬ Line (proj x)) :
    valOf x = if Wing (proj x) then 3 else if Special (proj x) then 2 else 1 := by
  simp [valOf,score,a,l]

theorem outer_bounds (a : ¬ Axis (proj x)) (l : ¬ Line (proj x)) :
    1 ≤ valOf x ∧ valOf x ≤ 3 := by
  rw [outside a l]
  split_ifs <;> norm_num

theorem axis_exact (h : Triple x y z) (ha : Axis (proj x)) :
    valOf x + valOf y + valOf z = 6 := by
  have hx : valOf x = 8 := by simp [valOf,score,ha]
  obtain ⟨i,hi⟩ := ha
  have hy := line_iff.mpr ⟨i,axis_orth hi h.second h.xy.rev⟩
  have hz := line_iff.mpr ⟨i,axis_orth hi h.third h.zx⟩
  rw [hx]
  by_cases sy : Special (proj y)
  · rw [on_line hy,if_pos sy,on_blue hz (partner h ⟨i,hi⟩ sy)]
    norm_num
  by_cases sz : Special (proj z)
  · rw [on_line hz,if_pos sz,on_blue hy (partner h.rot.rot.swap ⟨i,hi⟩ sz)]
    norm_num
  have by' : ¬ Blue (proj y) := fun e => sz (blue_partner h ⟨i,hi⟩ e)
  have bz : ¬ Blue (proj z) := fun e => sy (blue_partner h.rot.rot.swap ⟨i,hi⟩ e)
  rw [on_line hy,on_line hz,if_neg sy,if_neg sz,if_neg by',if_neg bz]
  norm_num

def Good (x y z : Vec K) :=
  0 ≤ valOf x + valOf y + valOf z ∧ valOf x + valOf y + valOf z ≤ 6

theorem Good.rotate (h : Good y z x) : Good x y z := by
  unfold Good at *
  constructor <;> linarith

theorem axis_good (h : Triple x y z) (ha : Axis (proj x)) : Good x y z := by
  rw [Good,axis_exact h ha]
  norm_num

theorem three_lines (h : Triple x y z) (a : ¬ Axis (proj x)) (b : ¬ Axis (proj y))
    (c : ¬ Axis (proj z)) (u : Line (proj x)) (v : Line (proj y)) (w : Line (proj z)) :
    Good x y z := by
  unfold Good
  rw [on_line u,on_line v,on_line w,if_pos (distinct_special h u v c),
    if_pos (distinct_special h.rot v w a),if_pos (distinct_special h.rot.rot w u b)]
  norm_num

theorem two_lines (h : Triple x y z) (c : ¬ Axis (proj z))
    (u : Line (proj x)) (v : Line (proj y)) (w : ¬ Line (proj z)) :
    Good x y z := by
  constructor
  · by_cases bx : Blue (proj x)
    · have by' : ¬ Blue (proj y) := no_blue_pair h.xy bx
      rw [outside c w,if_pos (blue_wing h bx v c)]
      linarith [(line_bounds u).1,plain_line v by']
    by_cases by' : Blue (proj y)
    · rw [outside c w,if_pos (blue_wing h.swap by' u c)]
      linarith [(line_bounds v).1,plain_line u bx]
    rw [outside c w,if_pos (distinct_special h u v c)]
    split <;> linarith [plain_line u bx,plain_line v by']
  · linarith [(line_bounds u).2,(line_bounds v).2,(outer_bounds c w).2]

theorem one_line (b : ¬ Axis (proj y)) (c : ¬ Axis (proj z))
    (u : Line (proj x)) (v : ¬ Line (proj y)) (w : ¬ Line (proj z)) : Good x y z := by
  constructor <;> linarith [line_bounds u,outer_bounds b v,outer_bounds c w]

theorem wing_good (h : Triple x y z) (a : ¬ Axis (proj x)) (b : ¬ Axis (proj y))
    (c : ¬ Axis (proj z)) (u : ¬ Line (proj x)) (v : ¬ Line (proj y)) (w : ¬ Line (proj z))
    (hw : Wing (proj x)) : Good x y z := by
  unfold Good
  rw [outside a u,outside b v,outside c w,if_pos hw,
    if_neg (no_wing_pair h.xy hw),if_neg (no_wing_pair h.zx.rev hw)]
  by_cases sy : Special (proj y)
  · rw [if_pos sy,if_neg (no_wing_special_pair h hw sy)]
    norm_num
  rw [if_neg sy]
  split <;> norm_num

/-- Exhaustion by the numbers of zero-coordinate columns, then by wing
membership. The same row Gram identity is used in every ordering. -/
theorem all_bases (h : Triple x y z) : Good x y z := by
  by_cases a : Axis (proj x)
  · exact axis_good h a
  by_cases b : Axis (proj y)
  · exact (axis_good h.rot b).rotate
  by_cases c : Axis (proj z)
  · exact (axis_good h.rot.rot c).rotate.rotate
  by_cases u : Line (proj x)
  · by_cases v : Line (proj y)
    · by_cases w : Line (proj z)
      · exact three_lines h a b c u v w
      · exact two_lines h c u v w
    by_cases w : Line (proj z)
    · exact (two_lines h.rot.rot b w u v).rotate.rotate
    · exact one_line b c u v w
  by_cases v : Line (proj y)
  · by_cases w : Line (proj z)
    · exact (two_lines h.rot a v w u).rotate
    · exact (one_line c a v w u).rotate
  by_cases w : Line (proj z)
  · exact (one_line a b w u v).rotate.rotate
  by_cases wx : Wing (proj x)
  · exact wing_good h a b c u v w wx
  by_cases wy : Wing (proj y)
  · exact (wing_good h.rot b c a v w u wy).rotate
  by_cases wz : Wing (proj z)
  · exact (wing_good h.rot.rot c a b w u v wz).rotate.rotate
  unfold Good
  rw [outside a u,outside b v,outside c w,if_neg wx,if_neg wy,if_neg wz]
  split_ifs <;> norm_num

abbrev Plane (K : Type*) [RCLike K] := plane K 3
abbrev Basis (K : Type*) [RCLike K] := OrthonormalBasis (Fin 3) K (Plane K)

/-- Four times the ray projector, extended by zero at the origin. -/
def projector (v : Plane K) : Mat K :=
  fun i j => 4 * v.val i * conj (v.val j) / (‖v‖ : K)^2

/-- The affine shift makes the test nonnegative and centers its basis
sums at one, with error at most one third. -/
def witness (v : Plane K) : ℝ := (score (projector v) + 2) / 9

theorem witness_nonnegative (v : Plane K) : 0 ≤ witness v := by
  unfold witness score
  split_ifs <;> norm_num

theorem witness_upper (v : Plane K) : witness v ≤ 10/9 := by
  unfold witness score
  split_ifs <;> norm_num

theorem projector_smul (v : Plane K) (a : K) (ha : a ≠ 0) :
    projector (a • v) = projector v := by
  funext i j
  simp only [projector,Submodule.coe_smul_of_tower,PiLp.smul_apply,smul_eq_mul,map_mul,
    norm_smul,RCLike.ofReal_mul,mul_pow,← RCLike.mul_conj]
  rw [show 4 * (a * v.val i) * (conj a * conj (v.val j)) =
      a * conj a * (4 * v.val i * conj (v.val j)) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero ha (by simpa using ha))

theorem witness_smul (v : Plane K) (a : K) (ha : a ≠ 0) : witness (a • v) = witness v := by
  rw [witness,witness,projector_smul v a ha]

private theorem measurable_exists {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : α → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∃ i, P x i} := by
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion h

private theorem measurable_forall {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : α → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i, P x i} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter h

theorem witness_borel (K : Type*) [RCLike K] :
    @Measurable (Plane K) ℝ (borel (Plane K)) _ witness := by
  letI := borel (Plane K)
  haveI : BorelSpace (Plane K) := ⟨rfl⟩
  letI := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  have hc (i : I) : Continuous (fun v : Plane K => v.val i) := by
    exact (EuclideanSpace.proj (𝕜 := K) (ι := Fin (3+1)) i).continuous.comp
      (continuous_subtype_val (p := fun v => v ∈ plane K 3))
  have hm (i j : I) : Measurable (fun v : Plane K => projector v i j) := by
    have hn : Continuous (fun v : Plane K => (‖v‖ : K) ^ 2) :=
      ((RCLike.continuous_ofReal (K := K)).comp continuous_norm).pow 2
    have ht : Continuous (fun v : Plane K => 4 * v.val i * conj (v.val j)) :=
      ((continuous_const (y := (4 : K))).mul (hc i)).mul (RCLike.continuous_conj.comp (hc j))
    exact ht.measurable.div hn.measurable
  have a : MeasurableSet {v : Plane K | Axis (projector v)} := by
    unfold Axis
    apply measurable_exists
    intro i
    exact measurable_forall fun k => measurableSet_eq_fun (hm k i) measurable_const
  have l : MeasurableSet {v : Plane K | Line (projector v)} := by
    unfold Line
    exact measurable_exists fun i => measurableSet_eq_fun (hm i i) measurable_const
  have s : MeasurableSet {v : Plane K | Special (projector v)} := by
    unfold Special
    apply measurable_exists
    intro i
    apply measurable_exists
    intro j
    exact (MeasurableSet.const (i ≠ j)).inter (measurableSet_eq_fun (hm i j) measurable_const)
  have b : MeasurableSet {v : Plane K | Blue (projector v)} := by
    unfold Blue
    apply measurable_exists
    intro p
    apply measurable_forall
    intro i
    apply measurable_forall
    intro k
    exact measurableSet_eq_fun (measurable_const.mul (hm (p i) (p k))) measurable_const
  have w : MeasurableSet {v : Plane K | Wing (projector v)} := by
    unfold Wing
    apply measurable_exists
    intro p
    apply measurable_exists
    intro j
    apply measurable_forall
    intro i
    exact measurableSet_eq_fun (measurable_const.mul (hm (p i) (p j.succ))) measurable_const
  have hs : Measurable (fun v : Plane K => score (projector v)) :=
    Measurable.ite a measurable_const (Measurable.ite l
      (Measurable.ite s measurable_const (Measurable.ite b measurable_const measurable_const))
      (Measurable.ite w measurable_const (Measurable.ite s measurable_const measurable_const)))
  exact (hs.add measurable_const).div measurable_const

def column (v : Plane K) : Vec K := fun i => 2 * v.val i

theorem projector_unit {v : Plane K} (hv : ‖v‖ = 1) :
    projector v = proj (column v) := by
  funext i j
  simp [projector,proj,column,hv,map_ofNat]
  ring

theorem column_inner (u v : Plane K) :
    ∑ i, column u i * conj (column v i) = 4 * ⟪v, u⟫_K := by
  change _ = 4 * ⟪v.val, u.val⟫_K
  rw [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [column,RCLike.inner_apply,map_mul,map_ofNat]
  ring

theorem column_unit {v : Plane K} (hv : ⟪v,v⟫_K = 1) : UnitCol (column v) := by
  constructor
  · have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
    simp [PiLp.inner_apply,ones,RCLike.inner_apply] at h
    unfold column
    rw [← Finset.mul_sum,h,mul_zero]
  · unfold proj
    rw [column_inner,hv,mul_one]

theorem column_orth (b : Basis K) {i j : Fin 3} (h : i ≠ j) :
    Orth (column (b i)) (column (b j)) := by
  unfold Orth
  rw [column_inner,b.orthonormal.inner_eq_zero (Ne.symm h),mul_zero]

theorem basis_triple (b : Basis K) :
    Triple (column (b 0)) (column (b 1)) (column (b 2)) := by
  have un (i : Fin 3) : ⟪b i,b i⟫_K = 1 := by
    exact ((orthonormal_iff_ite.mp b.orthonormal) i i).trans (if_pos rfl)
  refine ⟨column_unit (un _),column_unit (un _),
    column_unit (un _),column_orth b (by decide),column_orth b (by decide),
    column_orth b (by decide),?_⟩
  intro i j
  have h := b.sum_inner_mul_inner (vertex K 3 i) (vertex K 3 j)
  have hc (k : Fin 3) : ⟪b k,vertex K 3 j⟫_K = conj ((b k).val j) := by
    exact (congrArg (starRingEnd K) (analysis_coeff (𝕜 := K) (d := 3) j (b k))).symm.trans
      (inner_conj_symm (𝕜 := K) (b k) (vertex K 3 j)) |>.symm
  rw [Fin.sum_univ_three,gram] at h
  simp only [hc,analysis_coeff] at h
  simp only [proj,column,map_mul,map_ofNat,gramEntry]
  split <;> rename_i he <;> norm_num [he] at h <;> linear_combination 4 * h

theorem witness_sum (b : Basis K) :
    ∑ i, witness (b i) =
      (valOf (column (b 0)) + valOf (column (b 1)) + valOf (column (b 2)) + 6) / 9 := by
  rw [Fin.sum_univ_three]
  simp only [witness,valOf,projector_unit (b.norm_eq_one _)]
  ring

theorem error_bound (b : Basis K) : |(∑ i, witness (b i)) - 1| ≤ 1/3 := by
  have h := all_bases (basis_triple b)
  unfold Good at h
  rw [witness_sum, abs_le]
  constructor <;> linarith

theorem vertex_axis (K : Type*) [RCLike K] (i : I) : Axis (projector (vertex K 3 i)) := by
  refine ⟨i,fun k => ?_⟩
  rw [projector,← RCLike.ofReal_pow, Simplex.norm_sq]
  have e (j : I) : (vertex K 3 i).val j =
      (if j = i then 1 else 0) - ((3 : K) + 1)⁻¹ := by
    exact (analysis_coeff (𝕜 := K) (d := 3) j (vertex K 3 i)).symm.trans
      ((gram K (d := 3) j i).trans (by norm_num))
  rw [e k,e i,if_pos rfl,gramEntry]
  simp only [RCLike.ofReal_div,RCLike.ofReal_add,RCLike.ofReal_natCast,RCLike.ofReal_one,
    map_sub,map_one,map_inv₀,map_add,map_ofNat]
  split <;> norm_num

theorem vertex_score (K : Type*) [RCLike K] (i : I) : witness (vertex K 3 i) = 10 / 9 := by
  simp [witness,score,vertex_axis]
  norm_num

theorem frame_value (K : Type*) [RCLike K] :
    (∑' i, ‖vertex K 3 i‖^2 * witness (vertex K 3 i)) = 10 / 3 := by
  rw [tsum_fintype]
  simp only [Simplex.norm_sq,vertex_score,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_num

private theorem through_ray (K : Type*) [RCLike K] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace K E] (basis : OrthonormalBasis (Fin 3) K E)
    {x : E} (hx : x ≠ 0) :
    ∃ (b : OrthonormalBasis (Fin 3) K E) (a : K), a ≠ 0 ∧ b 0 = a • x := by
  letI := FiniteDimensional.of_fintype_basis basis.toBasis
  obtain ⟨b,hb⟩ := Positive.basis_through (𝕜 := K) (E := E) (ι := Fin 3)
    (Module.finrank_eq_card_basis basis.toBasis) 0 (norm_smul_inv_norm (𝕜 := K) hx)
  exact ⟨b,_,inv_ne_zero (by simp [hx]),hb⟩

theorem axis_basis (K : Type*) [RCLike K] :
    ∃ b : Basis K, Axis (projector (b 0)) := by
  have hv := vertex_ne_zero K (d := 3) (by decide) 0
  obtain ⟨b,a,hn,hb⟩ := through_ray K (E := Plane K) (Simplex.basis K 3) hv
  refine ⟨b,?_⟩
  rw [hb,projector_smul _ _ hn]
  exact vertex_axis K _

/-- A basis through a vertex always realizes the upper endpoint. -/
theorem sum_at_axis (b : Basis K) (ha : Axis (projector (b 0))) :
    ∑ i, witness (b i) = 4/3 := by
  rw [projector_unit (b.norm_eq_one 0)] at ha
  rw [witness_sum,axis_exact (basis_triple b) ha]
  norm_num

theorem error_max (K : Type*) [RCLike K] :
    IsGreatest (Extrema.errors K 3 witness) (1/3) := by
  constructor
  · obtain ⟨b,ha⟩ := axis_basis K
    refine ⟨b,?_⟩
    change |(∑ i, witness (b i)) - 1| = 1/3
    rw [sum_at_axis b ha,abs_of_pos (by norm_num)]
    norm_num
  · rintro _ ⟨b,rfl⟩
    exact error_bound b

theorem exact_ratio (K : Type*) [RCLike K] :
    |(∑' i, ‖vertex K 3 i‖^2 * witness (vertex K 3 i)) - 1| /
      sSup (Extrema.errors K 3 witness) = 7 := by
  rw [(error_max K).csSup_eq,frame_value,abs_of_pos (by norm_num)]
  norm_num

theorem gamma_lower (K : Type*) [RCLike K] : ((7 : ℝ) : EReal) ≤ Extrema.gamma K 3 := by
  apply le_sSup
  refine ⟨witness,1/3,Fin 4,inferInstance,vertex K 3,witness_borel K,
    witness_nonnegative,witness_smul,by norm_num,(error_max K).isLUB,vertex_parseval K,?_⟩
  rw [← (error_max K).csSup_eq,exact_ratio]

theorem real_lower : ((7 : ℝ) : EReal) ≤ Extrema.gamma ℝ 3 := gamma_lower ℝ
theorem complex_lower : ((7 : ℝ) : EReal) ≤ Extrema.gamma ℂ 3 := gamma_lower ℂ

end ProjectiveMomentLifting.TetraTest
