import ProjectiveMomentLifting.ValuationBridge

noncomputable section
namespace ProjectiveMomentLifting.Residues
open ProjectiveMomentLifting.Orbit ProjectiveMomentLifting.Curves

variable {F : Type*} [Field F] (A : ValuationSubring ℝ) (φ : A →+* F)

private def Reduces (x : ℝ) (v : F) : Prop :=
  ∃ h : x ∈ A, φ ⟨x,h⟩ = v

private theorem reduces_nat (n : ℕ) : Reduces A φ n n := by
  rw [← map_natCast A.subtype n]
  exact ⟨(n : A).property, map_natCast φ n⟩

section
variable {A φ} {x y : ℝ} {v w : F}

private theorem Reduces.add (h : Reduces A φ x v) (k : Reduces A φ y w) :
    Reduces A φ (x+y) (v+w) := by
  obtain ⟨hx,rfl⟩ := h
  obtain ⟨hy,rfl⟩ := k
  exact ⟨A.add_mem _ _ hx hy,map_add φ ⟨x,hx⟩ ⟨y,hy⟩⟩

private theorem Reduces.mul (h : Reduces A φ x v) (k : Reduces A φ y w) :
    Reduces A φ (x*y) (v*w) := by
  obtain ⟨hx,rfl⟩ := h
  obtain ⟨hy,rfl⟩ := k
  exact ⟨A.mul_mem _ _ hx hy,map_mul φ ⟨x,hx⟩ ⟨y,hy⟩⟩

private theorem Reduces.inv [IsLocalHom φ] (h : Reduces A φ x v) (e : v*w = 1) :
    Reduces A φ x⁻¹ w := by
  obtain ⟨hx,rfl⟩ := h
  have hn := left_ne_zero_of_mul_eq_one e
  obtain ⟨y,hy⟩ := (isUnit_of_map_unit φ ⟨x,hx⟩ (isUnit_iff_ne_zero.mpr hn)).exists_right_inv
  have he := congrArg A.subtype hy
  rw [map_mul,map_one] at he
  have hi : x⁻¹ = (y : ℝ) := inv_eq_of_mul_eq_one_right he
  rw [hi]
  refine ⟨y.property,?_⟩
  change φ y = w
  apply mul_left_cancel₀ hn
  rw [← map_mul,hy,map_one,e]

end

variable [IsLocalHom φ] {c : Params} [CharP F c.p]

private theorem table_inverse (a : Arithmetic c) :
    (2+3*(c.t : F))*(c.u : F) = 1 := by
  have h := a.valid
  simp only [Params.valid,Bool.and_eq_true,beq_iff_eq] at h
  have he := congrArg (Nat.cast : ℕ → F) h.1.2
  rw [← CharP.cast_eq_mod F c.p] at he
  push_cast at he
  exact he

/-- The table determines the last seed from the image of twice the
cubic root. Both divisions use units detected in the residue field. -/
def Place.fromRoots (d : F) (hd : d^2 = 5) (a : Arithmetic c)
    (hr : Real.sqrt 3 ∈ A) (hs : Real.sqrt 33 ∈ A) (ht : 2*rho ∈ A)
    (er : residueEval A φ (Real.sqrt 3) = (c.r : F))
    (es : residueEval A φ (Real.sqrt 33) = (c.s : F))
    (et : residueEval A φ (2*rho) = 2*(c.t : F)) : Place c F := by
  have r : Reduces A φ (Real.sqrt 3) c.r :=
    ⟨hr,(residueEval_mem A φ hr).symm.trans er⟩
  have s : Reduces A φ (Real.sqrt 33) c.s :=
    ⟨hs,(residueEval_mem A φ hs).symm.trans es⟩
  have t : Reduces A φ (2*rho) (2*(c.t : F)) :=
    ⟨ht,(residueEval_mem A φ ht).symm.trans et⟩
  have h1 : Reduces A φ 1 1 := by simpa using reduces_nat A φ 1
  have h2 : Reduces A φ 2 2 := by simpa using reduces_nat A φ 2
  have h3 : Reduces A φ 3 3 := by simpa using reduces_nat A φ 3
  have h4 : Reduces A φ 4 4 := by simpa using reduces_nat A φ 4
  have h5 : Reduces A φ 5 5 := by simpa using reduces_nat A φ 5
  have tr : Reduces A φ rho c.t := by
    have q := t.mul (h2.inv (a.half (F := F)))
    rw [mul_comm (2:F) (c.t : F),mul_assoc (c.t : F),a.half,mul_one] at q
    norm_num [mul_comm (2:ℝ) rho,mul_assoc] at q
    exact q
  have inv := (h2.add (h3.mul tr)).inv (table_inverse (F := F) a)
  have last := (h4.mul ((h1.add tr).mul (h1.add tr))).mul inv
  apply Place.ofValuationSubring A φ c d hd
  intro x hx
  have aux (i : ℕ) (hi : i < 4) (e : Reduces A φ x (c.seed i)) :
      ∃ h : x ∈ A, ∃ j < 4, φ ⟨x,h⟩ = c.seed j := by
    obtain ⟨h,he⟩ := e
    exact ⟨h,i,hi,he⟩
  simp only [seeds,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · apply aux 0 (by decide)
    simpa [Params.seed] using h2
  · apply aux 1 (by decide)
    simpa [Params.seed,← CharP.cast_eq_mod F c.p] using h2.add (h2.mul r)
  · apply aux 2 (by decide)
    simpa [Params.seed,← CharP.cast_eq_mod F c.p] using h5.add s
  · apply aux 3 (by decide)
    simpa [Params.seed,← CharP.cast_eq_mod F c.p,div_eq_mul_inv,pow_two] using last

end ProjectiveMomentLifting.Residues
