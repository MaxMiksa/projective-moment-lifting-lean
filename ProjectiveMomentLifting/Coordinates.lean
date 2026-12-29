import ProjectiveMomentLifting.Realized
import ProjectiveMomentLifting.Haar
import ProjectiveMomentLifting.Simplex
import ProjectiveMomentLifting.Discretization

/-! Unit-vector coordinates for the compact basis model. The probability
condition uses all rank-one quadratic tests, not a chosen finite sample. -/

noncomputable section
namespace ProjectiveMomentLifting.Coordinates
open MeasureTheory Borel Measured Realized Kernels Grouped
open scoped InnerProductSpace ComplexConjugate

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] {p : Plan}

def Unit (E : Type*) [NormedAddCommGroup E] := {x : E // ‖x‖ = 1}
instance : TopologicalSpace (Unit E) := inferInstanceAs (TopologicalSpace {x : E // ‖x‖ = 1})
instance : MeasurableSpace (Unit E) := borel _
instance : BorelSpace (Unit E) := ⟨rfl⟩
instance : T2Space (Unit E) := inferInstanceAs (T2Space {x : E // ‖x‖ = 1})
def vec (x : Unit E) : E := x.val
theorem norm_vec (x : Unit E) : ‖vec x‖ = 1 := x.property
theorem vec_cont : Continuous (vec (E := E)) := continuous_subtype_val
local notation "G" => unitary (E →L[𝕜] E)
local notation "ip" => @inner 𝕜 E _

theorem compact_unit (_b : OrthonormalBasis (Fin p.d) 𝕜 E) : CompactSpace (Unit E) := by
  letI := FiniteDimensional.proper 𝕜 E
  have he : {x : E | ‖x‖ = 1} = Metric.sphere (0:E) 1 := by ext; simp
  exact isCompact_iff_compactSpace.mp (show IsCompact {x : E | ‖x‖ = 1} from
    he.symm ▸ isCompact_sphere (0:E) 1)

def bundle [CompactSpace (Unit E)] (g : Unit E → ℝ) (h : Continuous g) : F (Unit E) :=
  let hb := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  pack g h.measurable hb.choose fun x => hb.choose_spec x (Set.mem_univ x)

variable (b : OrthonormalBasis (Fin p.d) 𝕜 E)

abbrev Index (p : Plan) := Fin p.d × Fin p.d × Bool

def entry (i j : Fin p.d) (x : Unit E) := ip (b i) (vec x) * ip (vec x) (b j)

theorem entry_cont (i j : Fin p.d) : Continuous (entry b i j) :=
  (continuous_const.inner vec_cont).mul (vec_cont.inner continuous_const)

def coord (a : Index p) (x : Unit E) :=
  if a.2.2 then RCLike.re (entry b a.1 a.2.1 x) else RCLike.im (entry b a.1 a.2.1 x)

theorem coord_cont (a : Index p) : Continuous (coord b a) := by
  unfold coord
  cases ha : a.2.2 <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact RCLike.continuous_im.comp (entry_cont _ _ _)
  · exact RCLike.continuous_re.comp (entry_cont _ _ _)

def feature (a : Index p) : F (Unit E) :=
  letI := compact_unit b
  bundle (coord b a) (coord_cont b a)

theorem overlap_eq (x y : Unit E) : overlap (feature b) x y = ‖ip (vec x) (vec y)‖^2 := by
  have h (i j) :
      coord b (i,j,true) x * coord b (i,j,true) y +
        coord b (i,j,false) x * coord b (i,j,false) y =
      RCLike.re ((ip (vec x) (b i) * ip (b i) (vec y)) *
        (ip (vec y) (b j) * ip (b j) (vec x))) := by
    rw [show (ip (vec x) (b i) * ip (b i) (vec y)) *
        (ip (vec y) (b j) * ip (b j) (vec x)) =
        conj (entry b i j x) * entry b i j y by
          unfold entry; rw [map_mul, inner_conj_symm,inner_conj_symm]; ring]
    simp [coord,RCLike.mul_re]
  change (∑ a : Index p, coord b a x * coord b a y) = _
  simp_rw [Fintype.sum_prod_type,Fintype.sum_bool,h,← map_sum,← Finset.mul_sum,
    ← Finset.sum_mul,b.sum_inner_mul_inner]
  rw [← inner_conj_symm (vec y) (vec x),mul_comm,RCLike.conj_mul]
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

def col (i : Fin p.d) (u : G) : Unit E :=
  ⟨u.val (b i), (unitary.norm_map u _).trans (b.norm_eq_one _)⟩

theorem col_cont (i : Fin p.d) : Continuous (col b i) :=
  (Haar.eval_cont (𝕜 := 𝕜) (b i)).subtype_mk _

theorem resolution (u : G) (x : Unit E) :
    ∑ i, overlap (feature b) (col b i u) x = 1 := by
  simp_rw [overlap_eq]
  have h := (b.map (unitary.linearIsometryEquiv u)).sum_sq_norm_inner (vec x)
  rw [norm_vec,one_pow] at h
  simp_rw [OrthonormalBasis.map_apply] at h
  exact h

def act (u : G) : Unit E ≃ₜ Unit E :=
  (unitary.linearIsometryEquiv u).toHomeomorph.subtype
    (p := fun x => ‖x‖ = 1) (q := fun x => ‖x‖ = 1)
    (fun x => by change ‖x‖ = 1 ↔ ‖u.val x‖ = 1; rw [unitary.norm_map])

theorem invariant (u : G) (x y : Unit E) :
    overlap (feature b) (act u x) (act u y) = overlap (feature b) x y := by
  rw [overlap_eq, overlap_eq]
  exact congrArg (fun a : 𝕜 => ‖a‖^2) (unitary.inner_map_map u (vec x) (vec y))


theorem different [CompactSpace (Unit E)] (i j : Fin p.d) (hij : i ≠ j) :
    ∃ (f : F (Unit E)) (a c : G), Continuous (value f) ∧
      (∑ k, value f (col b k a)) ≠ ∑ k, value f (col b k c) := by
  let g : Unit E → ℝ := fun x => ‖ip (b i) (vec x)‖^2 * ‖ip (b j) (vec x)‖^2
  have hc : Continuous g :=
    ((continuous_const.inner vec_cont).norm.pow 2).mul
      ((continuous_const.inner vec_cont).norm.pow 2)
  let s := b i + b j
  have hi : ip (b i) s = 1 := by
    simp [s,inner_add_right,b.inner_eq_zero hij,inner_self_eq_norm_sq_to_K,b.norm_eq_one]
  have hj : ip (b j) s = 1 := by
    simp [s,inner_add_right,b.inner_eq_zero hij.symm,inner_self_eq_norm_sq_to_K,b.norm_eq_one]
  have hs : s ≠ 0 := by intro h; simp [h] at hi
  have ht := (b.norm_eq_one i).trans (norm_smul_inv_norm (𝕜 := 𝕜) hs).symm
  let u := Haar.rotation 𝕜 ht
  refine ⟨bundle g hc, 1,u,hc,?_⟩
  change (∑ k, g (col b k 1)) ≠ ∑ k, g (col b k u)
  have hz (k) : g (col b k 1) = 0 := by
    change ‖ip (b i) (b k)‖^2 * ‖ip (b j) (b k)‖^2 = 0
    by_cases h : i = k
    · subst k; simp [b.inner_eq_zero hij.symm]
    · simp [b.inner_eq_zero h]
  simp_rw [hz, Finset.sum_const_zero]
  apply ne_of_lt
  apply Finset.sum_pos' (fun _ _ => by unfold g; positivity)
  refine ⟨i,Finset.mem_univ _,?_⟩
  change 0 < ‖ip (b i) (u.val (b i))‖^2 * ‖ip (b j) (u.val (b i))‖^2
  have hu : u.val (b i) = _ := Haar.rotation_self (𝕜 := 𝕜) ht
  rw [hu,inner_smul_right,inner_smul_right,hi,hj]
  have hne := norm_pos_iff.mpr hs
  simp only [mul_one, norm_inv,RCLike.norm_ofReal,Real.norm_eq_abs,abs_norm]
  positivity

def columns : Columns p (feature b) (col b) where
  axis := col b ⟨0,hd p⟩ 1
  cont := col_cont b
  resolution := resolution b
  distinct := by
    letI := compact_unit b
    have ht := p.valid
    exact different b ⟨0,hd p⟩ ⟨1,by omega⟩ (by simp)
  rotate a c := by
    let u := c * a⁻¹
    refine ⟨act u,Equiv.mulLeft u, ?_,invariant b u,fun _ _ => rfl⟩
    change c * a⁻¹ * a = c
    simp

open scoped Haar
variable (o : Orbit p (feature b) (col b))
theorem frame_package (a : G) :
    (tests (ofOrbit o (columns b).axis) (columns b)).gamma = (tests (ofOrbit o (columns b).axis) (columns b)).gammaSigned ∧
    (tests (ofOrbit o (columns b).axis) (columns b)).gamma = (p.d:ℝ)*(slice (ofOrbit o (columns b).axis) (columns b)).cIso p.d a - 1 ∧
    (p.n = 2 → (tests (ofOrbit o (columns b).axis) (columns b)).gamma ≤ min (5*(p.d:ℝ)+1) (3*(p.d:ℝ)+13)) ∧
    (p.n = 1 → (tests (ofOrbit o (columns b).axis) (columns b)).gamma ≤ min (6*(p.d:ℝ)+1) (4*(p.d:ℝ)+9)) :=
  package (columns b) o a

end ProjectiveMomentLifting.Coordinates
