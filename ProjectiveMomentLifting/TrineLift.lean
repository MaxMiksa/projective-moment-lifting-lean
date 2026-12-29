import ProjectiveMomentLifting.Compensation
import ProjectiveMomentLifting.HitFrame
import ProjectiveMomentLifting.Reflection

noncomputable section
open Finset ComplexConjugate MeasureTheory
namespace ProjectiveMomentLifting.TrineLift
open Triangles Quotient Slopes TrineBounds HitFrame

variable (W : Chart) {u : Row}

def probe (u : Row) := value W 1 u / 3

theorem probe_bound (hu : p u ≤ 1) : |probe W u| ≤ 7/3 := by
  rw [probe,value,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact div_le_div_of_nonneg_right (score_bound W (p_nonneg u) hu _ _ _) (by norm_num)

theorem borel_probe : Measurable (probe W) := by
  have hc : Continuous (fun u : Row => conj u.2) := Complex.continuous_conj.comp continuous_snd
  have ht : Continuous T := continuous_const.mul (Complex.continuous_im.comp (continuous_fst.mul hc))
  have mt : Measurable t := ht.measurable.div mp
  have mh : Measurable h := Complex.continuous_re.measurable.comp (mz.pow_const 3)
  change Measurable (fun u => HitFrame.score W (p u) (t u) (1*h u) (1*(z u).re) / 3)
  simp only [one_mul]
  exact (HitFrame.measurable_score W mp mt mh (Complex.continuous_re.measurable.comp mz)).div_const _

theorem probe_phase (u : Row) (w : ℂ) (hw : ‖w‖ = 1) :
    probe W (w*u.1,w*u.2) = probe W u := by
  have hc : cross (w*u.1,w*u.2) = cross u := by
    have he : w * conj w = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hw]; simp
    simp only [cross,map_mul]
    calc
      _ = (w * conj w) * (u.1 * conj u.2) := by ring
      _ = _ := by rw [he,one_mul]
  obtain ⟨hp,hz,_⟩ := invariants u w hw
  simp only [probe,value,t,T,h,hp,hz,hc]

theorem probe_values :
    probe W a0 = 7/3 ∧ probe W a1 = 7/3 ∧ probe W a2 = 7/3 ∧
    probe W b0 = -(7/3) ∧ probe W b1 = -(7/3) ∧ probe W b2 = -(7/3) := by
  have aux (x y : ℝ) (hp : p (realRow x y) = 1) {s : ℝ} (hs : s = 1 ∨ s = -1)
      (he : f (realRow x y) = 3*s) : probe W (realRow x y) = 7/3*s := by
    have ht : t (realRow x y) = 0 := by simp [t,T,cross,realRow]
    rw [f,hp,show c 1 = 2 by norm_num [c]] at he
    have hh : h (realRow x y) = s := by linarith
    rcases hs with rfl|rfl <;> norm_num [probe,value,HitFrame.score,hp,ht,hh,power]
  obtain ⟨a,b,c,d,e,f⟩ := unit_rows
  obtain ⟨a',b',c',d',e',f'⟩ := values
  exact ⟨by simpa using aux _ _ a (Or.inl rfl) (by simpa using a'),
    by simpa using aux _ _ b (Or.inl rfl) (by simpa using b'),
    by simpa using aux _ _ c (Or.inl rfl) (by simpa using c'),
    by simpa using aux _ _ d (Or.inr rfl) (by simpa using d'),
    by simpa using aux _ _ e (Or.inr rfl) (by simpa using e'),
    by simpa using aux _ _ f (Or.inr rfl) (by simpa using f')⟩

theorem probe_gap : gap (probe W) = 14/3 := by
  obtain ⟨a,b,c,d,e,f⟩ := probe_values W
  norm_num [gap,plus,minus,a,b,c,d,e,f]

variable {K : Type*} [RCLike K]

def witness (x : Vec K 3) := probe W (project 0 1 x)

theorem borel_witness (K : Type*) [RCLike K] : Finite.BorelRay (witness W (K := K)) := by
  refine ⟨?_,⟨7/3,fun _ hx => probe_bound W (project_bound (by decide : (0 : Fin 3) ≠ 1) hx)⟩,?_⟩
  · letI := borel (Vec K 3)
    have hc : Continuous (project (K := K) (0 : Fin 3) 1) :=
      (embed_continuous.comp (continuous_apply 0)).prodMk (embed_continuous.comp (continuous_apply 1))
    have hm := hc.borel_measurable
    rw [← BorelSpace.measurable_eq (α := Row)] at hm
    exact (borel_probe W).comp hm
  intro x _ w hw
  simp only [witness,project,map_mul]
  exact probe_phase W (project 0 1 x) (embed w) ((embed_norm w).trans hw)

theorem basis_estimate {U : Square K 3} (hu : Basis U) :
    |∑ i, witness W (U i)| ≤ 1 :=
  by
    simp only [witness,probe,← Finset.sum_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr (by
      rw [one_mul]
      exact HitFrame.frame_bound W (projected (by decide : (0 : Fin 3) ≠ 1) hu))


theorem half_power : power W (1/2) = 2 := by
  have h := W.reciprocal 1 (by norm_num)
  norm_num at h
  norm_num [power,odds]
  linarith

theorem probe_axes : probe W (horizontal (1/2)) = 2/3 ∧ probe W (vertical (1/2)) = -(2/3) := by
  have hs : Real.sqrt (1/2) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  norm_num [probe,value,HitFrame.score,h,t,z,T,X,Y,p,cross,realRow,horizontal,vertical,hs,half_power]
  norm_num [pow_succ]

theorem radius (K : Type*) [RCLike K] :
    IsLeast (Radii (witness W (K := K))) 1 := by
  constructor
  · exact ⟨0,fun U hu => by simpa using basis_estimate W hu⟩
  have h₁ : probe W e = 7/3 := (probe_values W).1
  have h₂ : probe W (turn e) = -(7/3) := by
    rw [show turn e = b0 by simp [turn,e,a0,b0,realRow]]
    exact (probe_values W).2.2.2.1
  exact axis_radius K (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide) (probe W) (by simp [probe,value,HitFrame.score,p]) (by rw [h₁,(probe_axes W).2]; norm_num)
    (by rw [h₂,(probe_axes W).1]; norm_num)

theorem probe_plane (K : Type*) [RCLike K] (x y : ℝ) :
    witness W (realPlane (K := K) (realRow x y)) = probe W (realRow x y) := by
  simp [witness,realPlane,project,plane,embed_real,realRow]

theorem pairing (K : Type*) [RCLike K] : tau (witness W (K := K)) = 14/3 := by
  simpa only [tau,gap,plus,minus,a0,a1,a2,b0,b1,b2,Function.comp_apply,probe_plane] using probe_gap W

theorem distance_exact (K : Type*) [RCLike K] :
    IsLeast (Errors (witness W (K := K))) (7/3) := by
  constructor
  · refine ⟨fun _ _ => 0,by simp [Hermitian],fun x hx => ?_⟩
    simpa [Q,witness] using probe_bound W (project_bound (by decide : (0 : Fin 3) ≠ 1) hx)
  rintro R ⟨A,_,fit⟩
  have bound (x y : ℝ) (hp : p (realRow x y) = 1) :
      |(witness W (K := K) ∘ realPlane) (realRow x y) - (Q A ∘ realPlane) (realRow x y)| ≤ R := by
    rw [real_mass] at hp
    apply fit
    simp only [realPlane,realRow,Complex.ofReal_re]
    exact plane_unit (by decide) hp
  have hf := pairing W K
  have he := tau_quad A
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := unit_rows
  unfold tau gap plus minus at hf he
  simp only [a0,a1,a2,b0,b1,b2] at hf he h₁ h₂ h₃ h₄ h₅ h₆
  linarith only [hf,he,(abs_le.mp (bound _ _ h₁)).2,(abs_le.mp (bound _ _ h₂)).2,
    (abs_le.mp (bound _ _ h₃)).2,(abs_le.mp (bound _ _ h₄)).1,
    (abs_le.mp (bound _ _ h₅)).1,(abs_le.mp (bound _ _ h₆)).1]

include W in
theorem ratio_three (K : Type*) [RCLike K] : 7/3 ∈ Finite.ratios K 3 := by
  refine ⟨witness W,borel_witness W K,?_,?_⟩ <;> rw [(radius W K).csInf_eq]
  · norm_num
  · rw [(distance_exact W K).csInf_eq,div_one]

include W in
theorem quotient_three (K : Type*) [RCLike K] :
    ((7/3 : ℝ) : EReal) ≤ Extrema.quotient K 3 :=
  le_sSup ⟨_,ratio_three W K,rfl⟩

def reader (M : MatrixSpace) :=
  HitFrame.score W (weight M) (latitude M) (longitude M ^ 3).re (longitude M).re / 3

theorem reader_projector (x : Vec K 3) : reader W (projector x) = witness W x := by
  have diag (i : Fin 3) : (projector x i i).re = ‖embed (x i)‖ ^ 2 := by
    simp only [projector,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [reader,longitude,latitude,weight,diag,witness,probe,value,h,one_mul,
    t,z,X,Y,T,p,cross,project]
  rfl

theorem measurable_reader : Measurable (reader W) := by
  have hr (i j : Fin 3) : Continuous (fun M : MatrixSpace => (M i j).re) := by fun_prop
  have hi : Continuous (fun M : MatrixSpace => (M 0 1).im) := by fun_prop
  have mw : Measurable weight := ((hr 0 0).add (hr 1 1)).measurable
  have mt : Measurable latitude := (measurable_const.mul hi.measurable).div mw
  have ml : Measurable longitude := by
    have he : longitude = fun M =>
        ((((M 0 0).re - (M 1 1).re) / weight M : ℝ) : ℂ) +
        ((2*(M 0 1).re / weight M : ℝ) : ℂ) * Complex.I := by
      funext M; apply Complex.ext <;> simp [longitude]
    rw [he]
    exact (Complex.continuous_ofReal.measurable.comp
      (((hr 0 0).sub (hr 1 1)).measurable.div mw)).add
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (hr 0 1).measurable).div mw)).mul_const _)
  have mh : Measurable (fun M => (longitude M ^ 3).re) :=
    Complex.continuous_re.measurable.comp (ml.pow_const 3)
  exact (HitFrame.measurable_score W mw mt mh (Complex.continuous_re.measurable.comp ml)).div_const _

theorem marginal_integral (μ : Measure (Bases K)) [IsFiniteMeasure μ] :
    Integrable (reader W) (marginal μ) ∧
    (∫ M, reader W M ∂marginal μ) = ∫ b, basisSum (witness W) b ∂μ := by
  have hi (i : Fin 3) : Integrable (reader W ∘ coordinate i) μ := by
    apply (integrable_const (7/3 : ℝ)).mono'
      ((measurable_reader W).comp (coordinate_measurable i)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro b
    rw [Real.norm_eq_abs,Function.comp_apply,coordinate,reader_projector]
    exact probe_bound W (project_bound (by decide : (0 : Fin 3) ≠ 1) (row_unit (row_basis b) i))
  have hm (i : Fin 3) : Integrable (reader W) (μ.map (coordinate i)) :=
    (integrable_map_measure (measurable_reader W).aestronglyMeasurable
      (coordinate_measurable i).aemeasurable).mpr (hi i)
  refine ⟨integrable_finset_sum_measure.mpr (fun i _ => hm i),?_⟩
  unfold marginal
  rw [integral_finset_sum_measure (fun i _ => hm i)]
  have hsum : basisSum (witness W (K := K)) = fun b => ∑ i : Fin 3, (reader W ∘ coordinate i) b := by
    funext b
    simp only [basisSum,Function.comp_apply,coordinate,reader_projector]
  rw [hsum,integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map (coordinate_measurable i).aemeasurable (measurable_reader W).aestronglyMeasurable

open scoped ENNReal
theorem triangle_integral (u v w : Row) :
    Integrable (reader W) (triangle u v w) ∧
    (∫ M, reader W M ∂triangle u v w) =
      (witness W (realPlane (K := ℝ) u) + witness W (realPlane (K := ℝ) v) + witness W (realPlane (K := ℝ) w))/3 := by
  have hi (x : Row) : Integrable (reader W) (atom x) := integrable_dirac
  refine ⟨(((hi u).add_measure (hi v)).add_measure (hi w)).smul_measure (by simp),?_⟩
  rw [triangle,integral_smul_measure,integral_add_measure ((hi u).add_measure (hi v)) (hi w),
    integral_add_measure (hi u) (hi v)]
  simp [atom,reader_projector]
  ring

theorem marginal_pairing {μ ν : Measure (Bases K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hl : MarginalLift μ ν) :
    (∫ b, basisSum (witness W) b ∂μ) - (∫ b, basisSum (witness W) b ∂ν) = 14/3 := by
  unfold MarginalLift positiveTrine negativeTrine at hl
  have eq := congrArg (fun ρ : Measure MatrixSpace => ∫ M, reader W M ∂ρ) hl
  obtain ⟨hp,ep⟩ := marginal_integral W μ
  obtain ⟨hm,em⟩ := marginal_integral W ν
  obtain ⟨ht,et⟩ := triangle_integral W a0 a1 a2
  obtain ⟨hu,eu⟩ := triangle_integral W b0 b1 b2
  dsimp only at eq
  rw [integral_add_measure hp hu,integral_add_measure hm ht,ep,em,eu,et] at eq
  have he := pairing W ℝ
  simp only [tau,gap,plus,minus,Function.comp_apply] at he
  linarith only [eq,he]

include W in
theorem marginal_lower {μ ν : Measure (Bases K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hl : MarginalLift μ ν) : ((14/3 : ℝ) : EReal) ≤ variation μ ν :=
  le_sSup ⟨_,⟨basisSum (witness W),sum_measurable (borel_witness W K),
    fun b => basis_estimate W (row_basis b),(marginal_pairing W hl).symm⟩,rfl⟩

include W in
/-- Lower bound with exact equality of projector measures and dual variation. -/
theorem projectiveCost_lower (K : Type*) [RCLike K] :
    ((14/3 : ℝ) : EReal) ≤ projectiveCost K := by
  apply le_sInf
  rintro _ ⟨μ,ν,hμ,hν,hl,rfl⟩
  exact marginal_lower W hl


include W in
theorem real_lower : 7/3 ≤ Finite.Cquot ℝ 3 :=
  le_csSup (Intervals.bounded (by linarith [Reflection.real_three.1])) (ratio_three W ℝ)

include W in
theorem complex_lower : 7/3 ≤ Finite.Cquot ℂ 3 :=
  le_csSup (Intervals.bounded (by linarith [Intervals.complex_three.1])) (ratio_three W ℂ)

section Rotation

open Curves Real
variable {x y a b s r q : ℝ}

/-- The second invariant, besides total squared length, for the
dihedral action on unsigned coordinates. -/
def invariant (x y : ℝ) := y*(y-3*x)^2

theorem invariant_eq (hs : x+y ≠ 0) :
    invariant x y = (x+y)^3*(1-cheb (angle x y))/2 := by
  unfold invariant cheb angle
  field_simp
  ring

theorem orbit_iff (hx : 0 ≤ x) (hy : 0 ≤ y) :
    orbit x y a b ↔ x+y = a+b ∧ invariant x y = invariant a b := by
  have h : Real.sqrt (3*y*x)^2 = 3*y*x := Real.sq_sqrt (by positivity)
  have aux (he : b = x+y-a) :
      invariant x y - invariant a b =
        (a-x)*((4*a-x-3*y)^2-12*x*y) := by
    rw [he]
    unfold invariant
    ring
  constructor
  · rintro (⟨rfl,rfl⟩|⟨ha,hb⟩)
    · exact ⟨rfl,rfl⟩
    refine ⟨by linarith,sub_eq_zero.mp ?_⟩
    rw [aux hb]
    apply mul_eq_zero.mpr
    right
    rcases ha with e|e
    · rw [show 4*a-x-3*y = 2*√(3*y*x) by linarith]
      nlinarith
    rw [show 4*a-x-3*y = -2*√(3*y*x) by linarith]
    nlinarith
  rintro ⟨hs,hi⟩
  have hb : b = x+y-a := by linarith
  have he := sub_eq_zero.mpr hi
  rw [aux hb] at he
  rcases mul_eq_zero.mp he with h₁|h₁
  · exact Or.inl ⟨by linarith,by linarith⟩
  refine Or.inr ⟨?_,hb⟩
  have h₂ : (4*a-x-3*y)^2 = (2*√(3*y*x))^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with e|e
  · exact Or.inl (by linarith)
  exact Or.inr (by linarith)

theorem curve_iff : C x y ↔ invariant x y = 2+3*(x+y) := by
  have he : invariant x y - (2+3*(x+y)) =
      (y-(2+3*x))*((1+y)^2-3*x*y) := by unfold invariant; ring
  rw [← sub_eq_zero,he,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  rfl

/-- Both parametrizations of the two-hit curve pick a root of the
same quadratic at fixed total length. -/
def rootAt (s r : ℝ) : Prop := 4*r^2 + (2-3*s)*r + 1 = 0

theorem root_active (hr : rootAt s r) (hq : rootAt s q) :
    active r ↔ active q := by
  unfold rootAt at *
  have he : (r-q)*(4*r*q-1) = 0 := by
    linear_combination q*hr - r*hq
  rcases mul_eq_zero.mp he with h|h
  · rw [sub_eq_zero.mp h]
  exact active_symm (by linarith)

theorem root_param (hx : 0 < x) (hy : 0 < y) (ha : y = 2+3*x) :
    rootAt (x+y) (param x y) := by
  have h₁ := Real.sq_sqrt hy.le
  have h₂ := Real.sq_sqrt (show 0 ≤ 3*x by positivity)
  have he : 4*param x y - y - 3*x = 2*√y*√(3*x) := by
    unfold param
    nlinarith
  have hf : (4*param x y - y - 3*x)^2 = 12*x*y := by
    rw [he,mul_pow,mul_pow,h₁,h₂]
    ring
  unfold rootAt
  rw [ha] at hf ⊢
  linarith

theorem root_second (h : (1+y)^2 = 3*x*y) : rootAt (x+y) y := by
  unfold rootAt
  linarith

theorem C0_iff (hx : 0 < x) (hy : 0 < y) :
    C0 x y ↔ C x y ∧ ∃ r, rootAt (x+y) r ∧ active r := by
  constructor
  · intro h
    refine ⟨C0_C h,?_⟩
    rcases h with ⟨e,g⟩|⟨e,g⟩
    · exact ⟨_,root_param hx hy e,g⟩
    exact ⟨_,root_second e,g⟩
  rintro ⟨e|e,r,hr,h⟩
  · exact Or.inl ⟨e,(root_active hr (root_param hx hy e)).mp h⟩
  exact Or.inr ⟨e,(root_active hr (root_second e)).mp h⟩

theorem N_move (hs : x+y = a+b) (hi : invariant x y = invariant a b)
    (hn : N x y) : N a b := by
  obtain ⟨z,v,hz,hc,ho⟩ := hn
  have hz' : 0 < z := by linarith [Z_ge hz]
  have hv : 0 < v := by
    rcases hc with e|e
    · linarith
    by_contra! h
    have ht : 3*z*v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    have h₁ : 1+v = 0 := sq_eq_zero_iff.mp (by nlinarith)
    rw [show v = -1 by linarith] at e
    linarith
  have e := orbit_iff (a := x) (b := y) (T_pos hz' hv).le hz'.le
  obtain ⟨h₁,h₂⟩ := e.mp ho
  exact ⟨z,v,hz,hc,(orbit_iff (T_pos hz' hv).le hz'.le).mpr ⟨h₁.trans hs,h₂.trans hi⟩⟩

theorem P_move (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hs : x+y = a+b) (hi : invariant x y = invariant a b) : P x y ↔ P a b := by
  unfold P
  rw [C0_iff hx hy,C0_iff ha hb,curve_iff,curve_iff,hi,hs]
  exact or_congr Iff.rfl ⟨N_move hs hi,N_move hs.symm hi.symm⟩

theorem G_move (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hs : x+y = a+b) (he : cheb (angle x y) = cheb (angle a b)) :
    G x y = G a b := by
  have hi : invariant x y = invariant a b := by
    rw [invariant_eq (by positivity), invariant_eq (x := a) (y := b) (by positivity),hs,he]
  have hj : invariant y x = invariant b a := by
    have e (u v : ℝ) : invariant v u = (u+v)^3-invariant u v := by unfold invariant; ring
    rw [e x y,e a b,hs,hi]
  have h₁ := P_move hx hy ha hb hs hi
  have h₂ := P_move hy hx hb ha (by linarith) hj
  by_cases h : P x y
  · rw [G_of_P h,G_of_P (h₁.mp h)]
  rw [G,G,if_neg h,if_neg (mt h₁.mpr h)]
  by_cases k : P y x
  · rw [if_pos k,if_pos (h₂.mp k)]
  rw [if_neg k,if_neg (mt h₂.mpr k)]

end Rotation

section Certificate

open Curves
open scoped Classical

variable {x y z r : ℝ}

/-- Extension by antisymmetrization; on the open quadrant the two
terms agree after sign reversal. -/
def correction (p : ℝ × ℝ) := (G p.1 p.2 - G p.2 p.1)/2

theorem correction_eq (E : Exclusions) (hx : 0 < x) (hy : 0 < y) :
    correction (x,y) = G x y := by
  simp only [correction,G_swap E hx hy]
  ring

theorem correction_bound (x y : ℝ) : |correction (x,y)| ≤ 1 := by
  have h := abs_le.mp (G_abs x y)
  have h' := abs_le.mp (G_abs y x)
  simp only [correction,abs_le]
  constructor <;> linarith

def concrete (E : Exclusions) : Chart where
  B := B
  D := correction
  mb := measurable_B
  md := (measurable_G.sub (measurable_G.comp (measurable_snd.prodMk measurable_fst))).div_const _
  bounds x _ := by rcases B_range x with h|h|h <;> constructor <;> linarith
  reciprocal x _ := B_inv x
  half := B_half
  small := correction_bound
  odd x y := by simp only [correction]; ring
  rotate x y a b h k hs he := by
    rw [correction_eq E h.1 h.2.1,correction_eq E k.1 k.2.1]
    exact G_move h.1 h.2.1 k.1 k.2.1 hs he
  partner x y z h k he := by
    rw [correction_eq E h.1 h.2.1,correction_eq E k.1 k.2.1]
    have hp := (abs_le.mp (Compensation.one_hit_mul E h.1 h.2.1 he)).2
    unfold Compensation.hit at hp
    linarith only [hp]
  curve x y r h _ hq he := by
    rw [correction_eq E h.2.1 h.1]
    have hp := (abs_le.mp (Compensation.two_hits E h.2.1 h.1 hq
      (Or.inr ⟨by linarith,Or.inl rfl⟩))).1
    unfold Compensation.hit at hp
    linarith only [hp]

theorem all_bases (E : Exclusions) {U : Square K 3} (hu : Basis U) :
    |∑ i, witness (concrete E) (U i)| ≤ 1 :=
  basis_estimate _ hu

theorem quotient_real (E : Exclusions) : 7/3 ≤ Finite.Cquot ℝ 3 :=
  real_lower (concrete E)

theorem quotient_complex (E : Exclusions) : 7/3 ≤ Finite.Cquot ℂ 3 :=
  complex_lower (concrete E)

theorem transport (E : Exclusions) (K : Type*) [RCLike K] :
    ((14/3 : ℝ) : EReal) ≤ projectiveCost K :=
  projectiveCost_lower (concrete E) K

end Certificate

end ProjectiveMomentLifting.TrineLift
