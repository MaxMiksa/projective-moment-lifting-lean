import ProjectiveMomentLifting.TripleTransport
import ProjectiveMomentLifting.TripleSlots

noncomputable section
namespace ProjectiveMomentLifting.Triple
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]

variable (d : OrthonormalBasis (Fin 3) 𝕜 E)

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
include d in
private theorem pairNorm (i j : Fin 3) (h : i ≠ j) (u v : 𝕜)
    (e : ‖u‖^2 + ‖v‖^2 = 1) : ‖u • d i + v • d j‖ = 1 := by
  have ho : ⟪u • d i,v • d j⟫_𝕜 = 0 := by
    simp [inner_smul_left,inner_smul_right,d.inner_eq_zero h]
  have he : ‖u • d i + v • d j‖^2 = 1 := by
    have hh := congrArg RCLike.re (show ⟪u • d i + v • d j,u • d i + v • d j⟫_𝕜 =
        ⟪u • d i,u • d i⟫_𝕜 + ⟪v • d j,v • d j⟫_𝕜 by
      rw [inner_add_left,inner_add_right,inner_add_right,ho,← inner_conj_symm (v • d j) (u • d i),ho]
      simp)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow,← RCLike.ofReal_pow,← RCLike.ofReal_pow] at hh
    simp only [map_add,RCLike.ofReal_re,norm_smul,d.norm_eq_one,mul_one,e] at hh
    exact hh
  nlinarith [norm_nonneg (u • d i + v • d j)]

set_option maxHeartbeats 1200000 in
include d in
/-- Realize three columns with zero diagonal in the given basis. Each
pair of columns shares only one row, so its phase can be fixed independently.
Transport the basis along the isometry matching the two Gram matrices. -/
theorem transversal {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : ‖⟪x,y⟫_𝕜‖^2 + ‖⟪y,z⟫_𝕜‖^2 + ‖⟪x,z⟫_𝕜‖^2 ≤ 3/4) :
    ∃ u : OrthonormalBasis (Fin 3) 𝕜 E,
      ⟪u 0,x⟫_𝕜 = 0 ∧ ⟪u 1,y⟫_𝕜 = 0 ∧ ⟪u 2,z⟫_𝕜 = 0 := by
  obtain ⟨a,b,c,ha,hb,hc,e,f,g⟩ := slots (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) h
  obtain ⟨p,q,hp,hq,pq⟩ := factors _ (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2) e
  obtain ⟨r,s,hr,hs,rs⟩ := factors _ hb.1 hc.1 f
  obtain ⟨t,v,ht,hv,tv⟩ := factors ⟪x,z⟫_𝕜 ha.1 (sub_nonneg.mpr hc.2) ((mul_comm _ _).trans g)
  let X := t • d 1 + p • d 2
  let Y := r • d 0 + q • d 2
  let Z := s • d 0 + v • d 1
  have x' : ‖X‖ = ‖x‖ := (pairNorm d 1 2 (by decide) t p (by linarith)).trans hx.symm
  have y' : ‖Y‖ = ‖y‖ := (pairNorm d 0 2 (by decide) r q (by linarith)).trans hy.symm
  have z' : ‖Z‖ = ‖z‖ := (pairNorm d 0 1 (by decide) s v (by linarith)).trans hz.symm
  have ip := orthonormal_iff_ite.mp d.orthonormal
  obtain ⟨T,tx,ty,tz⟩ := transport (𝕜 := 𝕜) x' y' z'
    (by simp +decide [X,Y,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ip,← pq,mul_comm])
    (by simp +decide [X,Z,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ip,← tv,mul_comm])
    (by simp +decide [Y,Z,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ip,← rs,mul_comm])
  refine ⟨d.map T,?_,?_,?_⟩
  · change ⟪T (d 0),x⟫_𝕜 = 0
    rw [← tx,T.inner_map_map]
    simp +decide [X,inner_add_right,inner_smul_right,ip]
  · change ⟪T (d 1),y⟫_𝕜 = 0
    rw [← ty,T.inner_map_map]
    simp +decide [Y,inner_add_right,inner_smul_right,ip]
  · change ⟪T (d 2),z⟫_𝕜 = 0
    rw [← tz,T.inner_map_map]
    simp +decide [Z,inner_add_right,inner_smul_right,ip]

end ProjectiveMomentLifting.Triple
