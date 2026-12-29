import ProjectiveMomentLifting.EqualRays
import Mathlib.Tactic.Module

noncomputable section
namespace ProjectiveMomentLifting.Equal
open Coordinates Anchor Grouped
open Set Filter Topology
open scoped ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {p : Plan}
    (b : OrthonormalBasis (Fin p.d) 𝕜 E)
local notation "U" => Coordinates.Unit E
local notation "Z" => (Fin p.d → E)

local notation "ip" => @inner 𝕜 E _

set_option maxHeartbeats 800000

variable {x w : U} {t : ℝ}

omit [FiniteDimensional 𝕜 E] [CompleteSpace E] in
theorem split_proj (x w u v : U) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : vec u = Haar.meridian 𝕜 (vec x) (vec w) t)
    (hv : vec v = Haar.meridian 𝕜 (vec x) (-vec w) t) :
    proj b u + proj b v = (2*t) • proj b x + (2*(1-t)) • proj b w := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, proj, hu, hv, Haar.meridian, inner_add_left,
    inner_smul_left, inner_neg_left, RCLike.conj_ofReal, smul_neg,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have ha : (↑(Real.sqrt t) : 𝕜)^2 = ↑t := by
    rw [← RCLike.ofReal_pow, Real.sq_sqrt ht.1]
  have hb : (↑(Real.sqrt (1-t)) : 𝕜)^2 = ↑(1-t) := by
    rw [← RCLike.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr ht.2)]
  rw [RCLike.ofReal_mul, RCLike.ofReal_mul, ← ha, ← hb]
  norm_num
  module

omit [FiniteDimensional 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem split_ne (x w u v : U) (ho : ip (vec x) (vec w) = 0)
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : vec u = Haar.meridian 𝕜 (vec x) (vec w) t)
    (hv : vec v = Haar.meridian 𝕜 (vec x) (-vec w) t) :
    proj b u ≠ proj b v := by
  intro h
  have he := congrArg (evaluate b (vec x)) h
  rw [evaluate_proj, evaluate_proj] at he
  have hw := inner_eq_zero_symm.mp ho
  have hu' : ip (vec u) (vec x) = (Real.sqrt t : 𝕜) := by
    simp [hu, Haar.meridian, inner_add_left, inner_smul_left, hw,
      inner_self_eq_norm_sq_to_K, norm_vec]
  have hv' : ip (vec v) (vec x) = (Real.sqrt t : 𝕜) := by
    simp [hv, Haar.meridian, inner_add_left, inner_smul_left, hw,
      inner_self_eq_norm_sq_to_K, norm_vec]
  rw [hu',hv'] at he
  have ha : (Real.sqrt t : 𝕜) ≠ 0 := by simp [Real.sqrt_ne_zero'.mpr ht.1]
  have hb : (Real.sqrt (1-t) : 𝕜) ≠ 0 := by
    simp [Real.sqrt_ne_zero'.mpr (sub_pos.mpr ht.2)]
  have e := smul_right_injective E ha he
  rw [hu,hv,Haar.meridian,Haar.meridian] at e
  have ew := smul_right_injective E hb (add_left_cancel e)
  have hn := congrArg (ip (vec w)) ew
  simp [inner_neg_right, inner_self_eq_norm_sq_to_K, norm_vec] at hn
  have hbad := congrArg RCLike.re hn
  norm_num at hbad

omit [FiniteDimensional 𝕜 E] in
theorem pair (x w : U) (ho : ip (vec x) (vec w) = 0) (ht : t ∈ Ioo (0:ℝ) 1)
    (s : Finset Z) (ha : t ∉ s.image (level b (vec x))) :
    ∃ u v : U, proj b u ∉ s ∧ proj b v ∉ s ∧ proj b u ≠ proj b v ∧
      level b (vec x) (proj b u) = t ∧ level b (vec x) (proj b v) = t ∧
      centered b u + centered b v =
        (2*t) • centered b x + (2*(1-t)) • centered b w := by
  have hh := Ioo_subset_Icc_self ht
  obtain ⟨hu,he⟩ := Haar.meridian_spec (norm_vec x) (norm_vec w) ho hh
  obtain ⟨hv,hf⟩ := Haar.meridian_spec (norm_vec x) ((norm_neg _).trans (norm_vec w))
    (show ip (vec x) (-vec w) = 0 by rw [inner_neg_right,ho,neg_zero]) hh
  let u : U := ⟨_,hu⟩
  let v : U := ⟨_,hv⟩
  have eu := (level_proj b (vec x) u).trans he
  have ev := (level_proj b (vec x) v).trans hf
  refine ⟨u,v, fun h => ha (Finset.mem_image.mpr ⟨_,h,eu⟩),
    fun h => ha (Finset.mem_image.mpr ⟨_,h,ev⟩), split_ne b x w u v ho ht rfl rfl,
    eu, ev, ?_⟩
  unfold centered
  rw [sub_add_sub_comm, split_proj b x w u v hh rfl rfl]
  module

omit [FiniteDimensional 𝕜 E] in
theorem quartet (x w : U) (ho : ip (vec x) (vec w) = 0)
    (r : ℝ) (hr : |r| < 1/2) :
    Block (proj b) (centered b) 4
      ((2+r) • centered b x + (2-r) • centered b w) := by
  classical
  intro s
  let bad := s.image (level b (vec x))
  let f := fun a : ℝ => 1+r/2-a
  obtain ⟨rl,ru⟩ := abs_lt.mp hr
  have ht : ∀ᶠ a in 𝓝[<] (1/4:ℝ), a ∈ Ioo (0:ℝ) 1 ∧ f a ∈ Ioo (0:ℝ) 1 ∧
      a ≠ f a ∧ a ∉ bad ∧ f a ∉ bad := by
    filter_upwards [avoid bad, avoid (bad.image f), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show r/2 < (1:ℝ)/4 by linarith)),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
      with a ha hb hl h1 h2
    change a < 1/4 at hl
    refine ⟨⟨h2,by linarith⟩, ⟨?_,?_⟩, ?_, ha, fun h => hb ?_⟩
    · unfold f; linarith
    · unfold f; linarith
    · unfold f; linarith
    · exact Finset.mem_image.mpr ⟨_,h,by unfold f; ring⟩
  obtain ⟨a,ha,hf,hne,hu,hv⟩ := ht.exists
  obtain ⟨u,v,au,av,uv,eu,ev,h1⟩ := pair b x w ho ha s hu
  obtain ⟨y,z,ay,az,yz,ey,ez,h2⟩ := pair b x w ho hf s hv
  let g : Bool ⊕ Bool → U := Sum.elim (fun i => if i then u else v)
    (fun i => if i then y else z)
  have sep {l m : Z} (hl : level b (vec x) l = a) (hm : level b (vec x) m = f a) :
      l ≠ m := fun h => hne (hl.symm.trans ((congrArg _ h).trans hm))
  refine packBlock (by simp) s g ?_ ?_ ?_
  · rintro (i|i) (j|j) <;> cases i <;> cases j <;>
      simp [Function.comp, g, uv, uv.symm, yz, yz.symm, sep eu ey, sep eu ez, sep ev ey,
        sep ev ez, (sep eu ey).symm, (sep eu ez).symm, (sep ev ey).symm, (sep ev ez).symm]
  · rintro (i|i) <;> cases i <;> simp [g, au,av,ay,az]
  · simp only [Fintype.sum_sum_type, Fintype.sum_bool, g, Sum.elim_inl, Sum.elim_inr,
      if_true, Bool.false_eq_true, if_false, h1,h2]
    unfold f
    module

end ProjectiveMomentLifting.Equal
