import ProjectiveMomentLifting.Quotient
import ProjectiveMomentLifting.Beta
import ProjectiveMomentLifting.Grouped
import ProjectiveMomentLifting.Positive

noncomputable section
namespace ProjectiveMomentLifting.Finite
open MeasureTheory Grouped Quotient
open scoped ComplexConjugate
variable {K : Type*} [RCLike K] {d : ℕ}

def basisAverage (f : Vec K d → ℝ) (a : ℝ) : Prop :=
  ∃ μ : @Measure {U : Square K d // Basis U} (borel _), IsProbabilityMeasure μ ∧
    Integrable (fun U => ∑ i, f (U.val i)) μ ∧ (∫ U, ∑ i, f (U.val i) ∂μ) = a

theorem basisAverage.bound {f : Vec K d → ℝ} {a b r : ℝ} (h : basisAverage f a)
    (hr : ∀ U, Basis U → |(∑ i, f (U i))-b| ≤ r) : |a-b| ≤ r := by
  letI := borel {U : Square K d // Basis U}
  obtain ⟨μ,hμ,hi,rfl⟩ := h
  exact Positive.mean_bounds hi (fun U => hr _ U.property)

def affine (A : Square K d) (s t : ℝ) : Square K d :=
  fun i j => (s:K)*A i j + if i = j then (t:K) else 0

theorem hermitian_affine {A : Square K d} (ha : Hermitian A) (s t : ℝ) :
    Hermitian (affine A s t) := by
  intro i j
  unfold affine
  rw [map_add, map_mul, RCLike.conj_ofReal, ← ha i j]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem eval_affine (A : Square K d) (s t : ℝ) {x : Vec K d} (hx : UnitVec x) :
    Q (affine A s t) x = s * Q A x + t := by
  have h (i : Fin d) :
      (∑ j, affine A s t i j * x j) = (s:K) * (∑ j, A i j * x j) + (t:K)*x i := by
    simp [affine, add_mul, ite_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  unfold Q
  simp_rw [h, mul_add, Finset.sum_add_distrib, map_add, map_sum]
  have hx' : (∑ i, RCLike.re (conj (x i) * ((t:K) * x i))) = t := by
    have e (i : Fin d) : RCLike.re (conj (x i) * ((t:K) * x i)) = t * ‖x i‖^2 := by
      rw [mul_left_comm, RCLike.re_ofReal_mul]
      simp [RCLike.mul_re, RCLike.norm_sq_eq_def]
    simp_rw [e]
    rw [← Finset.mul_sum, hx, mul_one]
  rw [hx', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, RCLike.re_ofReal_mul]

/-- Ray averages on each latitude and the two Haar moments. -/
structure Orbit (f : Vec K d → ℝ) (a : ℝ) where
  h : Vec K d → ℝ → ℝ
  measurable : ∀ x, UnitVec x → Measurable (h x)
  bounded : ∀ x, UnitVec x → ∃ C, ∀ t ∈ Set.Ioo (0:ℝ) 1, |h x t| ≤ C
  m : ℝ
  A : Square K d
  matrix : Hermitian A
  mean : ∀ x, UnitVec x → (∫ t, h x t ∂Beta.base d a) = m
  moment : ∀ x, UnitVec x → (∫ t, t*h x t ∂Beta.base d a) = Q A x
  axis : ∀ x, UnitVec x → basisAverage f (f x + ((d:ℝ)-1)*h x 0)
  haar : basisAverage f (d*m)

structure Grouping (p : Plan) (f : Vec K p.d → ℝ) extends Orbit f p.a where
  mixture : ∀ x, UnitVec x → basisAverage f ((p.z:ℝ)*h x 0 +
    ((p.j:ℝ)*(∫ t, h x t ∂Beta.law (p.a+1) (((p.d:ℝ)-1)*p.a)) +
     (p.r:ℝ)*(∫ t, h x t ∂Beta.law p.a (((p.d:ℝ)-1)*p.a+1))))

theorem grouped_average {p : Plan} {f : Vec K p.d → ℝ} (G : Grouping p f)
    (x : Vec K p.d) (hx : UnitVec x) :
    basisAverage f ((p.z:ℝ)*G.h x 0 + (p.d:ℝ)*
      (p.j*Q G.A x + (p.r/((p.d:ℝ)-1))*(G.m-Q G.A x))) := by
  have hd : (1:ℝ) < p.d := by linarith [p.dimension]
  have ha : 0 < p.a := by
    have hn : 0 < p.n := by have := p.valid; omega
    unfold Plan.a
    positivity
  obtain ⟨C,hC⟩ := G.bounded x hx
  have hm := G.measurable x hx
  have hf : Integrable (G.h x) (Beta.base p.d p.a) :=
    Beta.bounded_integrable ha (mul_pos (sub_pos.mpr hd) ha) hm hC
  have ht : Integrable (fun t => t*G.h x t) (Beta.base p.d p.a) := by
    apply Beta.bounded_integrable ha (mul_pos (sub_pos.mpr hd) ha) (measurable_id.mul hm) (C := C)
    intro t h
    rw [id_eq, abs_mul, abs_of_pos h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2.le).trans (hC t h)
  have hh := G.mixture x hx
  rw [Beta.grouped_marginal hd ha _ _ hm hC] at hh
  have hsub : Integrable (fun t => G.h x t - t*G.h x t) (Beta.base p.d p.a) := hf.sub ht
  rw [← G.mean x hx, ← G.moment x hx, ← integral_sub hf ht,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (ht.const_mul _)
      (hsub.const_mul _), ← integral_const_mul]
  convert hh using 2
  congr 1
  funext t
  ring

theorem grouped_fit {p : Plan} {f : Vec K p.d → ℝ} (G : Grouping p f)
    {r : ℝ} (hr : r ∈ Radii f) : (1+p.L)*r ∈ Errors f := by
  obtain ⟨b,hb⟩ := hr
  refine ⟨affine G.A (p.d*(p.d*p.a+1)) (-p.d*p.a*G.m + (p.L-1)*(p.d*G.m-b)),
    hermitian_affine G.matrix _ _, ?_⟩
  intro x hx
  rw [eval_affine _ _ _ hx]
  have hA := (G.axis x hx).bound hb
  have hB := (grouped_average G x hx).bound hb
  have hL := zero_le_one.trans p.bounds.1
  have h : f x - ((p.d:ℝ)*(p.d*p.a+1)*Q G.A x +
      (-(p.d:ℝ)*p.a*G.m + (p.L-1)*(p.d*G.m-b))) =
      (f x + (p.d-1:ℝ)*G.h x 0 - b) - p.L *
      (p.z*G.h x 0 + p.d*(p.j*Q G.A x + (p.r/((p.d:ℝ)-1))*(G.m-Q G.A x)) - b) := by
    linear_combination G.h x 0 * p.equator - p.d*G.m*p.coefficients.1 +
      (p.d:ℝ)*Q G.A x*p.coefficients.2
  rw [h]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hA).1, mul_le_mul_of_nonneg_left (abs_le.mp hB).2 hL],
    by linarith [(abs_le.mp hA).2, mul_le_mul_of_nonneg_left (abs_le.mp hB).1 hL]⟩

/-- The exceptional marginal integrals after changing the order of integration. -/
structure Three (f : Vec ℝ 3 → ℝ) extends Orbit f (1/2) where
  reflected : Vec ℝ 3 → ℝ
  plain : Vec ℝ 3 → ℝ
  tail : ∀ x, UnitVec x → basisAverage f
    (reflected x + 2*plain x - 6*Q A x + 2*m)
  pair : ∀ x, UnitVec x → basisAverage f
    ((2*h x 0 + reflected x + 2*plain x + 3/2*Q A x + 1/2*m)/2)

theorem three_fit {f : Vec ℝ 3 → ℝ} (G : Three f) {r : ℝ} (hr : r ∈ Radii f) :
    4*r ∈ Errors f := by
  obtain ⟨b,hb⟩ := hr
  refine ⟨affine G.A (15/2) (-(3/2)*G.m), hermitian_affine G.matrix _ _, ?_⟩
  intro x hx
  rw [eval_affine _ _ _ hx]
  have h₁ := abs_le.mp ((G.axis x hx).bound hb)
  have h₂ := abs_le.mp ((G.tail x hx).bound hb)
  have h₃ := abs_le.mp ((G.pair x hx).bound hb)
  norm_num at h₁
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def BorelRay (f : Vec K d → ℝ) : Prop :=
  @Measurable _ _ (borel (Vec K d)) _ f ∧
  (∃ C : ℝ, ∀ x, UnitVec x → |f x| ≤ C) ∧
  ∀ x, UnitVec x → ∀ w : K, ‖w‖ = 1 → f (fun i => w * x i) = f x

def ratios (K : Type*) [RCLike K] (d : ℕ) : Set ℝ :=
  {c | ∃ f : Vec K d → ℝ, BorelRay f ∧ 0 < sInf (Radii f) ∧
    c = sInf (Errors f) / sInf (Radii f)}

def Cquot (K : Type*) [RCLike K] (d : ℕ) := sSup (ratios K d)

theorem witness_ratio (K : Type*) [RCLike K] (hd : 3 ≤ d) : 3/2 ∈ ratios K d := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  let c : Fin d := ⟨2,by omega⟩
  have h : a ≠ b := by simp [a,b]
  have h' : a ≠ c := by simp [a,c]
  have h'' : b ≠ c := by simp [b,c]
  refine ⟨witness a b, ⟨?_, ⟨3, fun x hx => witness_bound h hx⟩,
    fun x _ w hw => witness_phase a b x w hw⟩, ?_, ?_⟩
  · exact (witness_continuous a b).borel_measurable
  · rw [(full_delta K h h' h'').csInf_eq]
    norm_num
  · rw [(full_delta K h h' h'').csInf_eq, (hermitian_distance K h).csInf_eq]

theorem ratio_bounds (hd : 3 ≤ d) {U : ℝ} (hu : 0 < U)
    (hs : ∀ f : Vec K d → ℝ, BorelRay f → ∀ r ∈ Radii f, U*r ∈ Errors f) :
    3/2 ≤ Cquot K d ∧ Cquot K d ≤ U := by
  have hub : U ∈ upperBounds (ratios K d) := by
    rintro _ ⟨f,hf,hr,rfl⟩
    apply (div_le_iff₀ hr).mpr
    rw [mul_comm, ← div_le_iff₀ hu]
    have hne : (Radii f).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sInf_empty] at hr
      exact lt_irrefl _ hr
    apply le_csInf hne
    intro r h
    rw [div_le_iff₀ hu, mul_comm]
    refine csInf_le ⟨0, ?_⟩ (hs f hf r h)
    rintro R ⟨A,_,hR⟩
    let i : Fin d := ⟨0,by omega⟩
    let j : Fin d := ⟨1,by omega⟩
    have hij : i ≠ j := by simp [i,j]
    exact (abs_nonneg _).trans (hR _ (plane_unit hij (x := 1) (y := 0) (by norm_num)))
  exact ⟨le_csSup ⟨U,hub⟩ (witness_ratio K hd),
    csSup_le ⟨_,witness_ratio K hd⟩ (fun _ h => hub h)⟩

theorem grouped_quotient (K : Type*) [RCLike K] (p : Plan)
    (laws : ∀ f : Vec K p.d → ℝ, BorelRay f → Nonempty (Grouping p f)) :
    3/2 ≤ Cquot K p.d ∧ Cquot K p.d ≤ 1+p.L ∧ Cquot K p.d ≤ 4 := by
  have hd : 3 ≤ p.d := by have := p.valid; omega
  have h := ratio_bounds (K := K) hd (show 0 < 1+p.L by linarith [p.bounds.1])
    (fun f hf _ hr => grouped_fit (laws f hf).some hr)
  exact ⟨h.1,h.2,h.2.trans p.bounds.2.1⟩

theorem real_three (laws : ∀ f : Vec ℝ 3 → ℝ, BorelRay f → Nonempty (Three f)) :
    3/2 ≤ Cquot ℝ 3 ∧ Cquot ℝ 3 ≤ 4 :=
  ratio_bounds (by decide) (by norm_num) (fun f hf _ hr => three_fit (laws f hf).some hr)

end ProjectiveMomentLifting.Finite
