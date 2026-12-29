import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
namespace ProjectiveMomentLifting.SignedExtension
open MeasureTheory CompactlySupportedContinuousMap

theorem descend {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (l : V →ₗ[ℝ] W) (m : V →ₗ[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ f, |m f| ≤ B * ‖l f‖) :
    ∃ L : W →L[ℝ] ℝ, ‖L‖ ≤ B ∧ ∀ f, L (l f) = m f := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective l.rangeRestrict l.range_rangeRestrict
  have hr (g : LinearMap.range l) : l (s g) = g.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs g)
  have hm (g : LinearMap.range l) : ‖(m.comp s) g‖ ≤ B * ‖g‖ := by
    rw [Real.norm_eq_abs]
    exact (h (s g)).trans_eq (by rw [hr];rfl)
  obtain ⟨L,he,hn⟩ := Real.exists_extension_norm_eq (LinearMap.range l)
    ((m.comp s).mkContinuous B hm)
  refine ⟨L,hn.trans_le ((m.comp s).mkContinuous_norm_le hb hm),fun f => ?_⟩
  let g := l.rangeRestrict f
  have ht := h (s g - f)
  rw [map_sub,map_sub,hr,show g.val = l f from rfl,sub_self,norm_zero,mul_zero,
    abs_nonpos_iff,sub_eq_zero] at ht
  exact (he g).trans ht

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
local notation "D" => C(Y, ℝ)
local notation "W" => (D × D)

theorem total [Nonempty Y] (f : D) (a : ℝ) :
    ‖f‖ + |a| ≤ ‖((a • (1 : D) + f,a • (1 : D) - f) : W)‖ := by
  let u : W := (a • (1 : D) + f,a • (1 : D) - f)
  have ap (y : Y) : |a + f y| ≤ ‖u‖ ∧ |a - f y| ≤ ‖u‖ := by
    have h : ‖u.1 y‖ ≤ ‖u‖ := (u.1.norm_coe_le_norm y).trans (le_max_left _ _)
    have k : ‖u.2 y‖ ≤ ‖u‖ := (u.2.norm_coe_le_norm y).trans (le_max_right _ _)
    simpa only [u,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one,ContinuousMap.sub_apply,Real.norm_eq_abs] using And.intro h k
  have e (y : Y) : |f y| + |a| ≤ ‖u‖ := by
    obtain ⟨h,k⟩ := ap y
    rw [abs_le] at h k
    rcases le_total 0 (f y) with h'|h' <;> rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg h',abs_of_nonneg ha];linarith
    · rw [abs_of_nonneg h',abs_of_nonpos ha];linarith
    · rw [abs_of_nonpos h',abs_of_nonneg ha];linarith
    · rw [abs_of_nonpos h',abs_of_nonpos ha];linarith
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have h : 0 ≤ ‖u‖ - |a| := by linarith [e y,abs_nonneg (f y)]
  exact (le_sub_iff_add_le.mp ((ContinuousMap.norm_le _ h).mpr fun x =>
    by rw [Real.norm_eq_abs];exact le_sub_iff_add_le.mpr (e x)))

theorem positive {B : ℝ} {L : W →L[ℝ] ℝ} (hb : 0 ≤ B) (hl : ‖L‖ ≤ B)
    (he : L (1,1) = B) {f : W} (hf : 0 ≤ f) : 0 ≤ L f := by
  have aux (g : D) (h : 0 ≤ g) (hn : ‖g‖ ≤ ‖f‖) : ‖‖f‖ • (1 : D) - g‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro y
    have ht := (g.norm_coe_le_norm y).trans hn
    rw [Real.norm_eq_abs] at ht
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one,Real.norm_eq_abs,abs_le]
    have := show 0 ≤ g y from h y
    constructor <;> linarith [(abs_le.mp ht).2,norm_nonneg f]
  have ht : ‖‖f‖ • ((1,1) : W) - f‖ ≤ ‖f‖ := max_le
    (aux f.1 hf.1 (le_max_left _ _)) (aux f.2 hf.2 (le_max_right _ _))
  have hu := (L.le_opNorm _).trans (mul_le_mul hl ht (norm_nonneg _) hb)
  rw [map_sub,map_smul,smul_eq_mul,he,Real.norm_eq_abs] at hu
  nlinarith [(abs_le.mp hu).2]

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
theorem represent (l : D →ₗ[ℝ] ℝ) (h : ∀ f, 0 ≤ f → 0 ≤ l f) :
    ∃ μ : Measure Y, IsFiniteMeasure μ ∧ ∀ f : D, (∫ y, f y ∂μ) = l f := by
  let k : CompactlySupportedContinuousMap Y ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => l f.toContinuousMap
      map_add' := fun f g => map_add l f.toContinuousMap g.toContinuousMap
      map_smul' := fun a f => map_smul l a f.toContinuousMap }
  have hk : ∀ f, 0 ≤ f → 0 ≤ k f := fun f hf => h _ hf
  let μ := RealRMK.rieszMeasure hk
  have ht : IsFiniteMeasure μ := by unfold μ RealRMK.rieszMeasure; infer_instance
  exact ⟨μ,ht,fun f => RealRMK.integral_rieszMeasure hk ⟨f,HasCompactSupport.of_compactSpace _⟩⟩

theorem signed [Nonempty Y] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : V →ₗ[ℝ] D) (m : V →ₗ[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ f, |m f| ≤ B * ‖s f‖) :
    ∃ μ ν : Measure Y, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ.real Set.univ + ν.real Set.univ = B ∧
      ∀ f, (∫ y, s f y ∂μ) - (∫ y, s f y ∂ν) = m f := by
  let l : (V × ℝ) →ₗ[ℝ] W :=
    { toFun := fun z => (z.2 • (1 : D) + s z.1,z.2 • (1 : D) - s z.1)
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul,Prod.mk_add_mk]
        congr 1 <;> abel
      map_smul' := by
        intro a b
        simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_smul,RingHom.id_apply,
          Prod.smul_mk,smul_add,smul_sub,smul_smul] }
  let n : (V × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => m z.1 + B*z.2
      map_add' := by intros; simp;ring
      map_smul' := by intros; simp;ring }
  have hn (z : V × ℝ) : |n z| ≤ B * ‖l z‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hb]
    exact (add_le_add (h z.1) (le_refl (B*|z.2|))).trans
      ((mul_add B _ _).symm.trans_le (mul_le_mul_of_nonneg_left (total _ _) hb))
  obtain ⟨L,hL,e⟩ := descend l n hb hn
  have ht : L (1,1) = B := by
    have := e (0,1)
    simpa [l,n] using this
  let p : D →ₗ[ℝ] ℝ := L.toLinearMap.comp (LinearMap.inl ℝ D D)
  let q : D →ₗ[ℝ] ℝ := L.toLinearMap.comp (LinearMap.inr ℝ D D)
  obtain ⟨μ,hμ,em⟩ := represent p (fun f hf => positive hb hL ht (f := (f,0)) ⟨hf,le_rfl⟩)
  obtain ⟨ν,hν,en⟩ := represent q (fun f hf => positive hb hL ht (f := (0,f)) ⟨le_rfl,hf⟩)
  refine ⟨μ,ν,hμ,hν,?_,fun f => ?_⟩
  · have eq : p 1 + q 1 = B := by
      change L (1,0) + L (0,1) = B
      rw [← map_add];simpa using ht
    rw [← em,← en] at eq
    simpa using eq
  · rw [em,en]
    change L (s f,0) - L (0,s f) = _
    rw [← map_sub]
    simpa [l,n] using e (f,0)

end ProjectiveMomentLifting.SignedExtension
