import ProjectiveMomentLifting.Residues
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section
namespace ProjectiveMomentLifting.Residues
open ProjectiveMomentLifting.Orbit ProjectiveMomentLifting.Curves

variable {F : Type*} [Field F] (A : ValuationSubring ℝ) (φ : A →+* F)

/-- Extend the residue map by zero off its domain. -/
def residueEval (x : ℝ) : F := by
  classical
  exact if h : x ∈ A then φ ⟨x,h⟩ else 0

theorem residueEval_mem {x : ℝ} (hx : x ∈ A) :
    residueEval A φ x = φ ⟨x,hx⟩ := by
  rw [residueEval,dif_pos hx]

theorem mem_of_square_mem {x : ℝ} (hx : x^2 ∈ A) : x ∈ A := by
  rcases A.mem_or_inv_mem x with h | h
  · exact h
  by_cases hz : x = 0
  · rw [hz]; exact A.zero_mem
  have hm := A.mul_mem _ _ hx h
  rwa [sq,mul_assoc,mul_inv_cancel₀ hz,mul_one] at hm

theorem inv_mem_of_residue_ne_zero [IsLocalHom φ] {x : ℝ}
    (hx : x ∈ A) (hne : φ ⟨x,hx⟩ ≠ 0) : x⁻¹ ∈ A := by
  obtain ⟨y,hy⟩ := (isUnit_of_map_unit φ ⟨x,hx⟩ (isUnit_iff_ne_zero.mpr hne)).exists_right_inv
  have he := congrArg A.subtype hy
  rw [map_mul,map_one] at he
  have hi : x⁻¹ = (y : ℝ) := inv_eq_of_mul_eq_one_right he
  rw [hi]
  exact y.property

/-- Only the four seed images and the chosen square root in the target
are required. Square roots in the source need no extra integrality data. -/
def Place.ofValuationSubring [IsLocalHom φ] (c : Params) (d : F) (hd : d^2 = 5)
    (hs : ∀ s ∈ seeds, ∃ h : s ∈ A, ∃ i < 4, φ ⟨s,h⟩ = c.seed i) :
    Place c F where
  d := d
  hd := hd
  good x := x ∈ A
  ev := residueEval A φ
  nat n := by
    rw [← map_natCast A.subtype n]
    exact (n : A).property
  cast n := by
    rw [← map_natCast A.subtype n]
    exact (residueEval_mem A φ (n : A).property).trans (map_natCast φ n)
  add := fun {x y} hx hy => A.add_mem x y hx hy
  mul := fun {x y} hx hy => A.mul_mem x y hx hy
  sub := fun {_ _} hx hy => A.toSubring.sub_mem hx hy
  plus := by
    intro x y hx hy
    rw [residueEval_mem A φ (A.add_mem x y hx hy),residueEval_mem A φ hx,
      residueEval_mem A φ hy]
    exact map_add φ ⟨x,hx⟩ ⟨y,hy⟩
  times := by
    intro x y hx hy
    rw [residueEval_mem A φ (A.mul_mem x y hx hy),residueEval_mem A φ hx,
      residueEval_mem A φ hy]
    exact map_mul φ ⟨x,hx⟩ ⟨y,hy⟩
  minus := by
    intro x y hx hy
    have h : x-y ∈ A := A.toSubring.sub_mem hx hy
    rw [residueEval_mem A φ h,residueEval_mem A φ hx,residueEval_mem A φ hy]
    exact map_sub φ ⟨x,hx⟩ ⟨y,hy⟩
  invert := by
    intro x hx he
    rw [residueEval_mem A φ hx] at he
    exact inv_mem_of_residue_ne_zero A φ hx he
  square := fun {_} => mem_of_square_mem A
  seed := by
    intro s h
    obtain ⟨hm,i,hi,he⟩ := hs s h
    exact ⟨hm,i,hi,(residueEval_mem A φ hm).trans he⟩

end ProjectiveMomentLifting.Residues
