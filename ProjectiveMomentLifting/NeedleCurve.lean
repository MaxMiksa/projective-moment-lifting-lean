import ProjectiveMomentLifting.MovingPrice

noncomputable section
namespace ProjectiveMomentLifting.Moving
open Borel Kernels ProjectiveModel Grouped Haar Selection
open Filter Topology
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [MeasurableSpace E]
    {p : Plan} (b : OrthonormalBasis (Fin p.d) 𝕜 E) (c : Chart 𝕜 E)
local notation "ip" => @inner 𝕜 E _
local notation "X" => Rays c
local notation "Y" => Frames 𝕜 E p.d

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
def firstSlot (p : Plan) : Fin p.d := ⟨0,by have := p.valid; omega⟩

def needleBasis (x : X) : OrthonormalBasis (Fin p.d) 𝕜 E :=
  b.map (unitary.linearIsometryEquiv (rotation 𝕜
    ((b.norm_eq_one (firstSlot p)).trans (unit c x).symm)))

theorem needleBasis_first (x : X) : needleBasis b c x (firstSlot p) = x.val := by
  simp only [needleBasis,OrthonormalBasis.map_apply]
  exact rotation_self (𝕜 := 𝕜) ((b.norm_eq_one (firstSlot p)).trans (unit c x).symm)

def parameter (K : Type*) [RCLike K] (k : ℕ) : K := ↑(1 / ((k : ℝ)+1))

theorem parameter_injective : Function.Injective (parameter 𝕜) := by
  intro i j h
  simpa [parameter,one_div] using h

theorem parameter_zero : Tendsto (parameter 𝕜) atTop (𝓝 0) := by
  unfold parameter
  simpa [Function.comp_def] using
    ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

def pencil (x : X) (k : ℕ) : E :=
  ∑ i : Fin p.d, (parameter 𝕜 k)^i.val • needleBasis b c x i

theorem pencil_ne (x : X) (k : ℕ) : pencil b c x k ≠ 0 := by
  let w := needleBasis b c x
  let j := firstSlot p
  intro h
  have e := congrArg (fun y => ip (w j) y) h
  have eq (i) : ip (w j) (w i) = if i = j then 1 else 0 := by
    split_ifs with hi
    · subst i
      simp [inner_self_eq_norm_sq_to_K,w.norm_eq_one]
    · exact w.inner_eq_zero (Ne.symm hi)
  change ip (w j) (∑ i : Fin p.d, (parameter 𝕜 k)^i.val • w i) = ip (w j) 0 at e
  simp only [inner_sum,inner_smul_right,eq,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,inner_zero_right] at e
  simp [j,firstSlot] at e

theorem pencil_limit (x : X) : Tendsto (pencil b c x) atTop (𝓝 x.val) := by
  have e : ∑ i : Fin p.d, (0:𝕜)^i.val • needleBasis b c x i = x.val := by
    rw [Finset.sum_eq_single (firstSlot p)]
    · rw [needleBasis_first]
      simp [firstSlot]
    · intro i _ hi
      have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [zero_pow hn,zero_smul]
    · simp
  rw [← e]
  exact tendsto_finset_sum _ (fun i _ => (parameter_zero.pow i.val).smul tendsto_const_nhds)

def needleUnit (x : X) (k : ℕ) := (‖pencil b c x k‖:𝕜)⁻¹ • pencil b c x k

theorem needleUnit_norm (x : X) (k : ℕ) : ‖needleUnit b c x k‖ = 1 :=
  norm_smul_inv_norm (pencil_ne b c x k)

theorem needleUnit_limit (x : X) : Tendsto (needleUnit b c x) atTop (𝓝 x.val) := by
  have h := pencil_limit b c x
  have u : Tendsto (fun k => (‖pencil b c x k‖:𝕜)) atTop (𝓝 1) := by
    simpa [Function.comp_def,unit] using
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto _).comp h.norm
  simpa [needleUnit] using (u.inv₀ one_ne_zero).smul h

def needle (x : X) (k : ℕ) := project c (needleUnit b c x k)

theorem needle_pair (x : X) (k : ℕ) (y : E) :
    ‖ip (needle b c x k).val y‖ = ‖ip (needleUnit b c x k) y‖ := by
  obtain ⟨z,hz,h⟩ := c.hs _ (needleUnit_norm b c x k)
  change ‖ip (c.r _) y‖ = _
  rw [h,inner_smul_left,norm_mul,RCLike.norm_conj,hz,one_mul]

end ProjectiveMomentLifting.Moving
