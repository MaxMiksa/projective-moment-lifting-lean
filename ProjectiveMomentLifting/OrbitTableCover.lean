import ProjectiveMomentLifting.OrbitTableTurn

namespace ProjectiveMomentLifting.Orbit

variable {F : Type*} [Field F] {c : Params} [CharP F c.p] {d x y : F}

theorem Arithmetic.enumerate (h : Arithmetic c) (hd : d^2 = 5) {a : F}
    (ha : Chain c a) (hp : Propagation a x y) : Hit c d x y := by
  obtain ⟨z,⟨i,hi,hz⟩,rfl⟩ := ha
  obtain ⟨w,hw⟩ := h.covered i (Nat.zero_le _) hi
  suffices ∃ q ∈ images c.p z w, val d q.1 = x ∧ val d q.2 = y by
    obtain ⟨q,hq,hx,hy⟩ := this
    exact ⟨q,⟨i,w,hi,hw,by rw [← hz]; exact hq⟩,hx,hy⟩
  have hr : rootsOK c.p z w = true := by
    simp only [row,Bool.and_eq_true] at hw
    rw [hz]
    exact hw.1.2
  simp only [rootsOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨hu,_⟩, _⟩,hb1⟩,hb2⟩,hA⟩,hB⟩ := hr
  have hlarge := h.large
  obtain ⟨v,b,hv,hb,ht⟩ := hp
  rcases hv with rfl|hv
  · have hu' := congrArg (Nat.cast : Nat → F) hu
    rw [← CharP.cast_eq_mod F c.p] at hu'
    push_cast at hu'
    have hh := congrArg (val d) hA
    rw [val_square hd,val_emb,← CharP.cast_eq_mod F c.p] at hh
    push_cast at hh
    let u := emb ((1+z)^2*w.invA%c.p)
    have he : val d u = b := by
      unfold u
      rw [val_emb,← CharP.cast_eq_mod F c.p]
      push_cast
      rw [← hb,mul_assoc,hu',mul_one]
    have hc : val d (scale c.p ((1+z)*w.invA) w.rootA)^2 = 3*(z:F)*val d u := by
      rw [val_scale,mul_pow,hh,he]
      push_cast
      rw [mul_pow,← hb]
      linear_combination 3*(z:F)*b*((2+3*(z:F))*w.invA+1)*hu'
    obtain ⟨q,hq,heq⟩ := h.triples d z u _ (bscale (by omega) _ _) hc
      (show Turn (z:F) (val d u) x y by rw [he]; exact ht)
    exact ⟨q,List.mem_append_left _ (List.mem_append_left _ hq),heq⟩
  · have hh := congrArg (val d) hB
    rw [val_square hd,val_emb,← CharP.cast_eq_mod F c.p,Nat.cast_mul,
      Nat.cast_sub (by omega),Nat.cast_add,CharP.cast_eq_zero F c.p] at hh
    push_cast at hh
    have he : (2*v-(3*(z:F)-2))^2 = val d w.rootB ^ 2 := by
      rw [hh]
      linear_combination 4*hv
    have hbr : bounded c.p w.rootB = true := by simp [bounded,hb1,hb2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · obtain ⟨q,hq,heq⟩ := h.branchB d z _ hbr v b hv hb ht e
      exact ⟨q,List.mem_append_left _ (List.mem_append_right _ hq),heq⟩
    rw [← val_neg hbr] at e
    obtain ⟨q,hq,heq⟩ := h.branchB d z _ (bneg (by omega) _) v b hv hb ht e
    exact ⟨q,List.mem_append_right _ hq,heq⟩

end ProjectiveMomentLifting.Orbit
