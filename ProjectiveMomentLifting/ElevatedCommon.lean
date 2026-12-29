import ProjectiveMomentLifting.ElevatedTree

noncomputable section
namespace ProjectiveMomentLifting.Elevated
open MeasureTheory hiding average
open Set Grouped Finite Blocks
open Quotient (Vec Radii Errors)
open DimensionBounds (Allowed scale)
open RealSeeds (dot score)

set_option maxHeartbeats 2000000

def cost (P N : ℕ) (f : ℝ → ℝ) (l k : List ℝ) :=
  (P:ℝ)/465817912560000000*(l.map f).sum - (N:ℝ)/465817912560000000*(k.map f).sum

def Dominated (P N : ℕ) (d : ℕ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ B, (∀ l k, Allowed d l → Allowed d k → cost P N f l k ≤ B) → z ≤ B

private theorem join_allowed {d e : ℕ} {l k : List ℝ} (hl : Allowed d l) (hk : Allowed e k)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    Allowed (d+e) (l.map (s*·) ++ k.map ((1-s)*·)) := by
  refine ⟨by simpa using Nat.add_le_add hl.1 hk.1,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg hs.1.le (hl.2.1 a ha)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (sub_nonneg.mpr hs.2.le) (hk.2.1 a ha)
  · have a := List.sum_map_mul_left l id s
    have b := List.sum_map_mul_left k id (1-s)
    simp only [id,List.map_id_fun,hl.2.2,hk.2.2,mul_one] at a b
    rw [List.sum_append,a,b]
    ring

theorem sync_join {P N : ℕ} {d e : ℕ} {s x y : ℝ} {f : ℝ → ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hx : Dominated P N d (scale f s) x) (hy : Dominated P N e (scale f (1-s)) y) :
    Dominated P N (d+e) f (x+y) := by
  intro B h
  apply le_sub_iff_add_le.mp
  apply hx
  intro l k hl hk
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply hy
  intro l' k' hl' hk'
  have e := h _ _ (join_allowed hl hl' hs) (join_allowed hk hk' hs)
  simp only [cost,List.map_append,List.sum_append,List.map_map,Function.comp_def,scale] at e ⊢
  unfold scale
  linarith


theorem mass_eq (r : Rows) : mass r = RealSeeds.mass r := by
  induction r with
  | nil => rfl
  | cons a r ih => cases a; simp [mass,RealSeeds.mass,ih]

theorem raised_length (n h t : ℕ) (l : List ℕ) :
    (raiseBy n h t l).length = l.length+h := by
  have aux (s : ℕ) (v : List ℕ) (i c : ℕ) : (step n s v i c).length = v.length+1 := by
    induction v generalizing i c with
    | nil => rfl
    | cons w v ih => simp [step,ih]
  induction h generalizing t l with
  | zero => rfl
  | succ h ih => rw [raiseBy,ih,aux]; omega

theorem identity {n d t h x y z P N : ℕ} {p r : Rows}
    (hv : check n d t h x y z P N p r = true) (g : ℕ → ℝ) :
    checkRows n d (t+n*h) p = true ∧ checkRows n d (t+n*h) r = true ∧
    RealSeeds.mass p = P * factor n h t ∧ RealSeeds.mass r = N * factor n h t ∧
    score g p + dot g 0 (raiseBy n h t [x,0,0]) =
      score g r + dot g 0 (raiseBy n h t [0,y,z]) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,mass_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hs,hl⟩,hp⟩,hr⟩,mp⟩,mr⟩,he⟩ := hv
  refine ⟨hp,hr,beq_iff_eq.mp mp,beq_iff_eq.mp mr,?_⟩
  obtain ⟨a,b⟩ := vector_eval g (raiseBy n h t [x,0,0]) 0
    (by rw [raised_length]; simp; omega)
  obtain ⟨u,v⟩ := vector_eval g (raiseBy n h t [0,y,z]) 0
    (by rw [raised_length]; simp; omega)
  rw [← b,← v,← (tally_eval g hs hp a).2,← (tally_eval g hs hr u).2,tree_eq he]


end ProjectiveMomentLifting.Elevated
