import ProjectiveMomentLifting.MovingBound
import ProjectiveMomentLifting.MovingCharge

/-! The universal linear lower bound. The two moving spikes are
compared after cancellation of a finite-dimensional correction.
The argument never integrates a map defined by the right inverse. -/
noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Kernels ProjectiveModel Grouped Haar Selection
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

theorem sparse {n : ℕ} (k : Fin n → ℕ) (hk : Function.Injective k) (z : X) :
    (∑ i, |value (charge c p.d (valid p) (axis b c (k i))) z|) ≤
      (p.d:ℝ)*p.d*4 := by
  classical
  let j : Fin p.d := ⟨0,by have := p.valid;omega⟩
  let w := b.map (unitary.linearIsometryEquiv (rotation 𝕜
    ((b.norm_eq_one j).trans (unit c z).symm)))
  have hw : w j = z.val := by
    simp only [w,OrthonormalBasis.map_apply]
    exact rotation_self (𝕜 := 𝕜) ((b.norm_eq_one j).trans (unit c z).symm)
  choose s hcard hs using (fun i => hits b (w.norm_eq_one i) k hk)
  let A := Finset.univ.biUnion s
  have ha : A.card ≤ p.d*p.d := Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun i _ => hcard i)).trans_eq (by simp))
  have h (i) : |value (charge c p.d (valid p) (axis b c (k i))) z| ≤
      if i ∈ A then (4:ℝ) else 0 := by
    let x := axis b c (k i)
    change |toll p.d (height 𝕜 x.val z.val)| ≤ _
    split_ifs with hi
    · exact toll_abs (valid p) _
    have hn (l) : ip (w l) x.val ≠ 0 := fun h =>
      hi (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hs l i (orthogonal b c h)⟩)
    let t (l) := ‖ip (w l) x.val‖^2
    have ht : ∑ l, t l = 1 := by unfold t; rw [w.sum_sq_norm_inner,unit,one_pow]
    have hpos (l) : 0 < t l := pow_pos (norm_pos_iff.mpr (hn l)) _
    have hn1 : t j ≠ 1 := by
      intro eq
      haveI : Nontrivial (Fin p.d) := Fin.nontrivial_iff_two_le.mpr (by have := p.valid;omega)
      obtain ⟨l,hl⟩ := exists_ne j
      exact (hpos l).ne' ((spike_sum (valid p) t (fun i => (hpos i).le) ht j eq).2 l hl)
    have eh : height 𝕜 x.val z.val = t j := by rw [height,norm_inner_symm]; simp only [t,hw]
    simp [eh,toll,hn1,(hpos j).ne']
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have e : Finset.univ.filter (fun i => i ∈ A) = A := by ext; simp
  rw [e]
  gcongr
  exact_mod_cast ha

def admissible (B : ℝ) : Prop :=
  0 ≤ B ∧ selection (momentSpace (feature b c)) (sumMap (ray (p := p) c) (ray_meas c)) B

def optimal : ℝ := sInf {B | admissible b c B}

theorem forced {B : ℝ} (h : admissible b c B) : threshold p.d ≤ B := by
  let C := (p.d:ℝ)*p.d*4
  let f (i) := charge c p.d (valid p) (axis b c i)
  have hd : 1 ≤ (p.d:ℝ) := by exact_mod_cast (show 1 ≤ p.d by have := p.valid;omega)
  have hc : 0 ≤ C := by unfold C;positivity
  apply obstruction h.2 h.1 (mul_nonneg (Nat.cast_nonneg p.d) hc) (axis b c) f
  · exact fun i => uniform_bound _ (by norm_num) fun z =>
      (Real.norm_eq_abs _).trans_le (toll_abs (valid p) _)
  · exact fun i => self (p := p) c _
  · exact fun i => price b c _
  · intro n k hk
    refine ⟨fun z => (sparse b c k hk z).trans (le_mul_of_one_le_left hc hd),fun y => ?_⟩
    simp_rw [sumMap_eval]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => sparse b c k hk (ray c j y))

theorem sandwich {B : ℝ} (h : admissible b c B) :
    threshold p.d ≤ optimal b c ∧ optimal b c ≤ B := by
  exact ⟨le_csInf ⟨B,h⟩ (fun _ => forced b c),csInf_le ⟨0,fun _ e => e.1⟩ h⟩

end ProjectiveMomentLifting.Moving
