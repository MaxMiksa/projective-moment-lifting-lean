import ProjectiveMomentLifting.Simplex

/-! Exact quadratic-integer certificates for the tetrahedral configuration. -/

namespace ProjectiveMomentLifting.Tetrahedron

abbrev I := Fin 4

/-- Coefficients in the basis consisting of one and the square root of five.
All finite checks below reduce to integer arithmetic in the kernel. -/
structure Quad where
  a : ℤ
  b : ℤ

instance : Add Quad := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub Quad := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul Quad := ⟨fun x y => ⟨x.a*y.a + 5*x.b*y.b, x.a*y.b + x.b*y.a⟩⟩
instance : Neg Quad := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance (n : ℕ) : OfNat Quad n := ⟨⟨n, 0⟩⟩

/-- A nonzero quadratic norm suffices; no converse is required. -/
def nz (x : Quad) := x.a*x.a != 5*x.b*x.b

def four {α : Type*} (a b c d : α) (i : I) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- Rescale the vector (0, 3+t, t-3, -2t) by (3+t)/2, with t² = 5.
Its outer product divided by the weight has trace four. -/
def beta : I → Quad := four 0 ⟨7,3⟩ (-2) ⟨-5,-3⟩
def weight : Quad := ⟨42,18⟩
def wing (j : Fin 3) (i : I) : Quad :=
  weight * (if i = j.succ then 3 else -1) - beta j.succ * beta i

def distinct (a b c d : I) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d

def pairCheck (u v : I → Quad) (a b c d : I) : Bool :=
  !distinct a b c d || nz (u 0*v a + u 1*v b + u 2*v c + u 3*v d)

/-- After ordering the distinguished pair first, solve the two linear
constraints on a column. The affine parameter is its first squared modulus,
and the common factor is the difference of the last two wing coordinates. -/
def slopes (w : I → Quad) : I → Quad :=
  four (w 2 - w 3) 0 (w 3 - w 0) (w 0 - w 2)
def offsets (w : I → Quad) : I → Quad :=
  four 0 (w 3 - w 2) (w 1 - w 3) (w 2 - w 1)

def dot (x y : I → Quad) := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3

def resultant (a b c d e f : Quad) :=
  (a*f-c*d)*(a*f-c*d) - (a*e-b*d)*(b*f-c*e)

/-- The two quadratic equations express the length and the second
special entry. A nonzero resultant excludes a common root. -/
def exclusion (w : I → Quad) (l m : I) :=
  let u := slopes w
  let v := offsets w
  let n := dot w w
  let t := 4 * (w 2 - w 3) * (w 2 - w 3)
  resultant (dot u u) (2 * dot u v - t) (dot v v)
    (n*u l*u m) (n*(u l*v m+v l*u m)+t*w l*w m) (n*v l*v m)

def checkSix (w : I → Quad) : Bool :=
  nz (exclusion w 0 1) && nz (exclusion w 0 2) && nz (exclusion w 0 3) &&
  nz (exclusion w 1 2) && nz (exclusion w 1 3) && nz (exclusion w 2 3)

/-- Choose the first unordered pair, sorting both it and its complement.
The second pair is independent and has six choices. -/
def certify (j : Fin 3) (a b c d : I) : Bool :=
  let w := wing j
  !distinct a b c d || !(a < b && c < d) || checkSix (four (w a) (w b) (w c) (w d))

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem beta_check : ∀ a b c d : I, pairCheck beta beta a b c d = true := by
  decide +kernel

theorem wing_check : ∀ j k : Fin 3, ∀ a b c d : I,
    pairCheck (wing j) (wing k) a b c d = true := by
  decide +kernel

theorem coordinates : ∀ j : Fin 3, ∀ i k : I,
    nz (wing j i) && (i == k || nz (wing j i - wing j k)) = true := by
  decide +kernel

theorem exclusion_check : ∀ j : Fin 3, ∀ a b c d : I, certify j a b c d = true := by
  decide +kernel

noncomputable section
open scoped ComplexConjugate

variable (K : Type*) [RCLike K]

def radical : K := ((Real.sqrt 5 : ℝ) : K)
theorem radical_sq : radical K ^ 2 = 5 := by
  rw [radical, ← RCLike.ofReal_pow, Real.sq_sqrt (by norm_num)]
  change ((↑(5 : ℕ) : ℝ) : K) = ↑(5 : ℕ)
  rw [RCLike.ofReal_natCast]

def ev (x : Quad) : K := (x.a : K) + x.b * radical K

@[simp] theorem ev_add (x y : Quad) : ev K (x+y) = ev K x + ev K y := by
  change ev K ⟨x.a+y.a,x.b+y.b⟩ = _
  simp [ev]
  ring

@[simp] theorem ev_sub (x y : Quad) : ev K (x-y) = ev K x - ev K y := by
  change ev K ⟨x.a-y.a,x.b-y.b⟩ = _
  simp [ev]
  ring

@[simp] theorem ev_mul (x y : Quad) : ev K (x*y) = ev K x * ev K y := by
  change ev K ⟨x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a⟩ = _
  simp [ev]
  linear_combination - (x.b : K) * y.b * radical_sq K

@[simp] theorem ev_num (n : ℕ) : ev K (OfNat.ofNat n) = (n : K) := by
  change ev K ⟨n,0⟩ = _
  simp [ev]

@[simp] theorem ev_real (x : Quad) : conj (ev K x) = ev K x := by
  simp [ev, radical]

theorem ev_ne {x : Quad} (h : nz x = true) : ev K x ≠ 0 := by
  simp [nz] at h
  intro he
  apply h
  have hn : (x.a : K)*x.a = 5*x.b*x.b := by
    unfold ev at he
    linear_combination ((x.a : K) - x.b * radical K) * he +
      (x.b : K)^2 * radical_sq K
  exact_mod_cast hn

theorem wing_ne (j : Fin 3) (i : I) : ev K (wing j i) ≠ 0 :=
  ev_ne K ((Bool.and_eq_true _ _).mp (coordinates j i i)).1

theorem wing_diff (j : Fin 3) {i k : I} (h : i ≠ k) :
    ev K (wing j i) - ev K (wing j k) ≠ 0 := by
  rw [← ev_sub]
  apply ev_ne
  simpa [h] using ((Bool.and_eq_true _ _).mp (coordinates j i k)).2

theorem perm_distinct (p : Equiv.Perm I) :
    distinct (p 0) (p 1) (p 2) (p 3) = true := by
  simp [distinct, p.injective.eq_iff]

theorem pair_ne {u v : I → Quad}
    (h : ∀ a b c d, pairCheck u v a b c d = true) (p : Equiv.Perm I) :
    ∑ i, ev K (u i) * ev K (v (p i)) ≠ 0 := by
  have e := h (p 0) (p 1) (p 2) (p 3)
  simp only [pairCheck, perm_distinct, Bool.not_true, Bool.false_or] at e
  simpa [Fin.sum_univ_four] using ev_ne K e

theorem six_ne (w : I → Quad) (h : checkSix w = true) {l m : I} (hl : l < m) :
    ev K (exclusion w l m) ≠ 0 := by
  simp only [checkSix, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  apply ev_ne
  fin_cases l <;> fin_cases m <;> first | assumption | contradiction

variable {K}

private theorem common_root {a b c d e f r : K}
    (h : a*r^2 + b*r + c = 0) (g : d*r^2 + e*r + f = 0) :
    (a*f-c*d)*(a*f-c*d) - (a*e-b*d)*(b*f-c*e) = 0 := by
  have hc : c = -(a*r^2 + b*r) := by linear_combination h
  have hf : f = -(d*r^2 + e*r) := by linear_combination g
  rw [hc,hf]
  ring

private theorem solve (w : I → Quad) (z : I → K)
    (hz : ∑ i, z i = 0) (ho : ∑ i, ev K (w i) * z i = 0)
    (hp : z 1 * conj (z 0) = -1) (i : I) :
    ev K (slopes w i) * (z 0 * conj (z 0)) + ev K (offsets w i) =
    (ev K (w 2) - ev K (w 3)) * z i * conj (z 0) := by
  rw [Fin.sum_univ_four] at hz ho
  have zero : ev K 0 = 0 := by change ev K ⟨0,0⟩ = _; simp [ev]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  rcases h with rfl | rfl | rfl | rfl <;> simp [slopes, offsets, four, zero]
  · ring
  · linear_combination (ev K (w 3) - ev K (w 2)) * hp
  · linear_combination conj (z 0) * (ev K (w 3) * hz - ho) +
      (ev K (w 1) - ev K (w 3)) * hp
  · linear_combination conj (z 0) * (ho - ev K (w 2) * hz) +
      (ev K (w 2) - ev K (w 1)) * hp

/-- Apply the exact resultant certificate directly to a possibly complex
column. Multiplication by the conjugate of its first coordinate avoids
choosing phases or dividing by any coordinate. -/
theorem no_common (w : I → Quad) (h : checkSix w = true)
    (z : I → K) (hz : ∑ i, z i = 0) (ho : ∑ i, ev K (w i) * z i = 0)
    (hu : ∑ i, z i * conj (z i) = 4)
    (hp : z 1 * conj (z 0) = -1) {l m : I} (hl : l < m)
    (hq : ev K (dot w w) * (z l * conj (z m)) + 4 * ev K (w l) * ev K (w m) = 0) :
    False := by
  have e₂ : ev K 2 = 2 := by change ev K ⟨2,0⟩ = _; norm_num [ev]
  have e₄ : ev K 4 = 4 := by change ev K ⟨4,0⟩ = _; norm_num [ev]
  let r := z 0 * conj (z 0)
  let D := ev K (w 2) - ev K (w 3)
  let u := slopes w
  let v := offsets w
  let g := fun i => ev K (u i) * r + ev K (v i)
  have prod (i j : I) : g i * g j = D^2 * r * (z i * conj (z j)) := by
    have hj := congrArg (starRingEnd K) (solve w z hz ho hp j)
    simp only [map_add, map_mul, map_sub, ev_real, starRingEnd_self_apply] at hj
    have hs : g j = D * conj (z j) * z 0 := by
      unfold g u v r D
      rw [mul_comm (z 0)]
      exact hj
    rw [hs, show g i = D * z i * conj (z 0) from solve w z hz ho hp i]
    unfold r
    ring
  have eq₁ : ev K (dot u u) * r^2 + ev K (2*dot u v - 4*(w 2-w 3)*(w 2-w 3))*r +
      ev K (dot v v) = 0 := by
    have hs : ∑ i, g i * g i = D^2 * r * 4 := by
      simp_rw [prod]
      rw [← Finset.mul_sum, hu]
    rw [Fin.sum_univ_four] at hs
    simp only [dot, ev_mul, ev_add, ev_sub, e₂, e₄]
    unfold g D at hs
    linear_combination hs
  have eq₂ : ev K (dot w w*u l*u m) * r^2 +
      ev K (dot w w*(u l*v m+v l*u m)+4*(w 2-w 3)*(w 2-w 3)*w l*w m)*r +
      ev K (dot w w*v l*v m) = 0 := by
    have hs := prod l m
    unfold g at hs
    simp only [ev_mul, ev_add, ev_sub, e₂, e₄]
    unfold D at hs
    linear_combination ev K (dot w w) * hs + (ev K (w 2) - ev K (w 3))^2 * r * hq
  apply six_ne K w h hl
  unfold exclusion resultant
  dsimp only
  simp only [ev_mul, ev_sub, ev_add] at eq₁ eq₂ ⊢
  exact common_root eq₁ eq₂

theorem cases_four (i : I) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i

theorem complete {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : Equiv.Perm I, p 0 = a ∧ p 1 = b ∧ p 2 = c := by
  have h : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      ∃ l : I, (∀ x y, four i j k l x = four i j k l y → x = y) ∧
        ∀ y, ∃ x, four i j k l x = y := by decide +kernel
  obtain ⟨d, hinj, hsur⟩ := h a b c hab hac hbc
  exact ⟨Equiv.ofBijective (four a b c d) ⟨fun {_ _} => hinj _ _, hsur⟩, rfl, rfl, rfl⟩

theorem sorted {a b : I} (hab : a < b) :
    ∃ p : Equiv.Perm I, p 0 = a ∧ p 1 = b ∧ p 2 < p 3 := by
  have h : ∀ i j : I, i < j → ∃ k l : I, k < l ∧
      (∀ x y, four i j k l x = four i j k l y → x = y) ∧
        ∀ y, ∃ x, four i j k l x = y := by decide +kernel
  obtain ⟨c,d,hle,hinj,hsur⟩ := h a b hab
  exact ⟨Equiv.ofBijective (four a b c d) ⟨fun {_ _} => hinj _ _, hsur⟩, rfl, rfl, hle⟩

theorem ordered_check (j : Fin 3) (p : Equiv.Perm I) (h : p 0 < p 1) (g : p 2 < p 3) :
    checkSix (wing j ∘ p) = true := by
  have e := exclusion_check j (p 0) (p 1) (p 2) (p 3)
  have he : wing j ∘ p = four (wing j (p 0)) (wing j (p 1)) (wing j (p 2)) (wing j (p 3)) := by
    funext i
    rcases cases_four i with rfl | rfl | rfl | rfl <;> rfl
  rw [he]
  simpa [certify, perm_distinct, h, g] using e

theorem weight_ne (K : Type*) [RCLike K] : ev K weight ≠ 0 := ev_ne K (by decide)

theorem beta_not_red (K : Type*) [RCLike K] (i j : I) :
    ev K (beta i) * ev K (beta j) + ev K weight ≠ 0 := by
  rw [← ev_mul, ← ev_add]
  exact ev_ne K ((by decide +kernel : ∀ i j : I, nz (beta i * beta j + weight) = true) i j)

theorem beta_ne (K : Type*) [RCLike K] (j : Fin 3) : ev K (beta j.succ) ≠ 0 :=
  ev_ne K ((by decide : ∀ j : Fin 3, nz (beta j.succ) = true) j)

end
end ProjectiveMomentLifting.Tetrahedron
