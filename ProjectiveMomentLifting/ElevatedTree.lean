import ProjectiveMomentLifting.ElevatedArithmetic
import ProjectiveMomentLifting.RealSeeds

noncomputable section
namespace ProjectiveMomentLifting.Elevated

open Tree
open RealSeeds (dot score)

theorem tree_eq {a b : Tree} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | leaf w =>
    cases b with
    | leaf v =>
      change (w == v) = true at h
      rw [beq_iff_eq] at h
      rw [h]
    | fork => contradiction
  | fork a c ha hb =>
    cases b with
    | leaf => contradiction
    | fork x y =>
      change ((a == x) && (c == y)) = true at h
      rw [Bool.and_eq_true] at h
      rw [ha h.1, hb h.2]

def Full : ℕ → Tree → Prop
  | 0, leaf _ => True
  | h+1, fork a b => Full h a ∧ Full h b
  | _, _ => False

def evalTree (g : ℕ → ℝ) : Tree → ℝ
  | leaf w => w * g 0
  | fork a b => evalTree (fun i => g (2*i)) a + evalTree (fun i => g (2*i+1)) b

theorem empty_eval (g : ℕ → ℝ) (h : ℕ) :
    Full h (zero h) ∧ evalTree g (zero h) = 0 := by
  induction h generalizing g with
  | zero => simp [zero,Full,evalTree]
  | succ h ih =>
    simp only [zero,Full,evalTree,(ih g).1,ih,add_zero,and_self]

theorem insert_eval (g : ℕ → ℝ) {h i : ℕ} (hi : i < 2^h) (w : ℕ)
    {t : Tree} (ht : Full h t) :
    Full h (insert i w t) ∧ evalTree g (insert i w t) = w*g i + evalTree g t := by
  induction h generalizing t g i with
  | zero =>
    have e : i = 0 := by simpa using hi
    cases t with
    | fork => simp [Full] at ht
    | leaf => simp [insert,Full,evalTree,e,add_mul,add_comm]
  | succ h ih =>
    rw [pow_succ] at hi
    cases t with
    | leaf => simp [Full] at ht
    | fork a b =>
      rw [Full] at ht
      rw [insert]
      split
      · rename_i he
        rw [beq_iff_eq] at he
        obtain ⟨u,v⟩ := ih (fun j => g (2*j)) (show i/2 < 2^h by omega) ht.1
        exact ⟨⟨u,ht.2⟩, by rw [evalTree,v,show 2*(i/2)=i by omega,evalTree,add_assoc]⟩
      · rename_i he
        rw [beq_iff_eq] at he
        obtain ⟨u,v⟩ := ih (fun j => g (2*j+1)) (show i/2 < 2^h by omega) ht.2
        exact ⟨⟨ht.1,u⟩, by rw [evalTree,v,show 2*(i/2)+1=i by omega,evalTree,add_left_comm]⟩

theorem vector_eval (g : ℕ → ℝ) (l : List ℕ) (i : ℕ) (hl : i+l.length ≤ 512) :
    Full 9 (vector l i) ∧ evalTree g (vector l i) = dot g i l := by
  induction l generalizing i with
  | nil => exact empty_eval g 9
  | cons w l ih =>
    rw [List.length_cons] at hl
    obtain ⟨u,v⟩ := ih (i+1) (by omega)
    obtain ⟨a,b⟩ := insert_eval g (show i < 2^9 by norm_num; omega) w u
    exact ⟨a,by rw [vector,b,v,dot]⟩

theorem row_eval (g : ℕ → ℝ) (w : ℕ) (l : List ℕ) (hl : l.sum < 512)
    {t : Tree} (ht : Full 9 t) :
    Full 9 (row w l t) ∧ evalTree g (row w l t) = w*(l.map g).sum + evalTree g t := by
  induction l with
  | nil => simp [row,ht]
  | cons i l ih =>
    rw [List.sum_cons] at hl
    obtain ⟨u,v⟩ := ih (by omega)
    obtain ⟨a,b⟩ := insert_eval g (show i < 2^9 by norm_num; omega) w u
    exact ⟨a,by rw [row,b,v,List.map_cons,List.sum_cons,mul_add,add_assoc]⟩

theorem tally_eval (g : ℕ → ℝ) {n d s : ℕ} (hs : s ≤ n*512)
    {r : Rows} (hr : checkRows n d s r = true) {t : Tree} (ht : Full 9 t) :
    Full 9 (tally r t) ∧ evalTree g (tally r t) = score g r + evalTree g t := by
  induction r with
  | nil => simp [tally,score,ht]
  | cons a r ih =>
    obtain ⟨w,l⟩ := a
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
    have hl : l.sum < 512 := by
      by_contra! h
      have := Nat.mul_le_mul_left n h
      omega
    obtain ⟨u,v⟩ := ih hr.2
    obtain ⟨a,b⟩ := row_eval g w l hl u
    exact ⟨a,by rw [tally,b,v,score,add_assoc]⟩

end ProjectiveMomentLifting.Elevated
