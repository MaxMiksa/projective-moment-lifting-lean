import Mathlib.Analysis.NormedSpace.Extend
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ProjectiveMomentLifting.Budget
open LinearMap
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Law (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  (V → ℝ) →ₗ[ℝ] ℝ

def mass (L : Law V) := L (fun _ => 1)

structure Moments (L : Law V) (v : V) : Prop where
  mono : ∀ f g : V → ℝ, (∀ x, f x ≤ g x) → L f ≤ L g
  mean : ∀ a : V, L (fun x => ⟪a,x⟫) = ⟪a,v⟫
  energy : L (fun x => ‖x‖ ^ 2) = mass L

lemma const_eval (L : Law V) (c : ℝ) : L (fun _ => c) = c * mass L := by
  have h : L (fun _ => c * 1) = c * mass L := L.map_smul c (fun _ => (1 : ℝ))
  simpa only [mul_one] using h

lemma sum_eval (L : Law V) (f g : V → ℝ) :
    L (fun x => f x + g x) = L f + L g := L.map_add f g

lemma scale_eval (L : Law V) (c : ℝ) (f : V → ℝ) :
    L (fun x => c * f x) = c * L f := L.map_smul c f

lemma first {L : Law V} {v : V} (h : Moments L v) :
    L (fun x => ‖x‖) ≤ mass L := by
  have a := h.mono (fun x => 2 * ‖x‖) (fun x => ‖x‖ ^ 2 + 1)
    (fun x => by dsimp; linarith [sq_nonneg (‖x‖ - 1)])
  rw [scale_eval, sum_eval, h.energy, const_eval] at a
  linarith

def pair (L : Law V) : Law V where
  toFun f := L (fun x => L (fun y => f (x+y)))
  map_add' f g := by simp only [Pi.add_apply, sum_eval]
  map_smul' c f := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, scale_eval]

lemma pair_mass (L : Law V) : mass (pair L) = mass L * mass L := by
  change L (fun _ => mass L) = _
  rw [const_eval]

lemma pair_energy {L : Law V} (h : Moments L 0) :
    pair L (fun x => ‖x‖ ^ 2) = 2 * mass L ^ 2 := by
  change L (fun x => L (fun y => ‖x+y‖ ^ 2)) = _
  have eq (x : V) : L (fun y => ‖x+y‖ ^ 2) = mass L * ‖x‖ ^ 2 + mass L := by
    simp only [norm_add_sq_real, sum_eval, scale_eval, h.mean, inner_zero_right, h.energy,
      const_eval]
    ring
  simp only [eq, sum_eval, scale_eval, h.energy, const_eval]
  ring

def halfSum (L : Law V) : Law V where
  toFun f := pair L (fun x => f ((Real.sqrt 2)⁻¹ • x))
  map_add' f g := by simp only [Pi.add_apply, sum_eval]
  map_smul' c f := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, scale_eval]

lemma half_mass (L : Law V) : mass (halfSum L) = mass L * mass L := pair_mass L

lemma rt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
lemma rt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma half_moments {L : Law V} (h : Moments L 0) : Moments (halfSum L) 0 := by
  constructor
  · intro f g he
    exact h.mono _ _ (fun x => h.mono _ _ (fun y => he ((Real.sqrt 2)⁻¹ • (x+y))))
  · intro a
    change L (fun x => L (fun y => ⟪a,(Real.sqrt 2)⁻¹ • (x+y)⟫)) = _
    simp only [real_inner_smul_right, inner_add_right, scale_eval, sum_eval, const_eval,
      h.mean, inner_zero_right, mul_zero, add_zero]
    rw [show (fun x => ⟪a,x⟫ * mass L) = (fun x => mass L * ⟪a,x⟫) by
      funext x; ring, scale_eval, h.mean, inner_zero_right]
    ring
  · rw [half_mass]
    change pair L (fun x => ‖(Real.sqrt 2)⁻¹ • x‖ ^ 2) = _
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr rt), mul_pow,
      inv_pow, rt2, scale_eval, pair_energy h]
    ring

def K := 3 + 2 * Real.sqrt 2
def cross := 4 + 2 * Real.sqrt 2

/-- The infimum of all centered bounds improves under the normalized
independent sum. This replaces passage to a limit along powers of two. -/
lemma centered {g : V → ℝ} {E A : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ A)
    (hg : ∀ x, g x ≤ A * ‖x‖)
    (hom : ∀ (c : ℝ) x, g (c • x) = c * g x)
    (add : ∀ x y, |g (x+y) - g x - g y| ≤ E * (‖x‖ + ‖y‖ + ‖x+y‖))
    {L : Law V} (h : Moments L 0) : L g ≤ K * E * mass L := by
  let D := {C : ℝ | 0 ≤ C ∧ ∀ P : Law V, Moments P 0 → P g ≤ C * mass P}
  have haD : A ∈ D := by
    refine ⟨ha, fun P hp => ?_⟩
    have u := hp.mono g (fun x => A * ‖x‖) hg
    rw [scale_eval] at u
    exact u.trans (mul_le_mul_of_nonneg_left (first hp) ha)
  have hn : D.Nonempty := ⟨A,haD⟩
  let C := sInf D
  have hc : 0 ≤ C := le_csInf hn fun _ h' => h'.1
  have mp (P : Law V) (hp : Moments P 0) : 0 ≤ mass P := by
    have a := hp.mono (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one)
    rw [const_eval, const_eval] at a
    linarith
  have best (P : Law V) (hp : Moments P 0) : P g ≤ C * mass P := by
    rcases (mp P hp).eq_or_lt with hz|hz
    · rw [← hz, mul_zero]
      simpa [← hz] using haD.2 P hp
    exact (div_le_iff₀ hz).mp (le_csInf hn fun _ hm => (div_le_iff₀ hz).mpr (hm.2 P hp))
  let r := Real.sqrt 2
  have hr : 0 < r := rt
  have improve : (r*C + E*(2+r))/2 ∈ D := by
    refine ⟨by positivity, fun P hp => ?_⟩
    rcases (mp P hp).eq_or_lt with hz|hz
    · simpa [← hz] using best P hp
    have b := best (halfSum P) (half_moments hp)
    have f := first (half_moments hp)
    rw [half_mass] at b f
    change pair P (fun x => g (r⁻¹ • x)) ≤ _ at b
    change pair P (fun x => ‖r⁻¹ • x‖) ≤ _ at f
    simp only [hom, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      scale_eval, inv_mul_le_iff₀ hr] at b f
    have u := hp.mono (fun x => P (fun y => g x + g y))
      (fun x => P (fun y => g (x+y) + E * (‖x‖ + ‖y‖ + ‖x+y‖)))
      (fun x => hp.mono _ _ (fun y => by linarith [(abs_le.mp (add x y)).1]))
    have right (k : V → ℝ) : P (fun x => k x * mass P) = mass P * P k := by
      rw [← scale_eval]; congr 1; funext x; ring
    simp only [sum_eval, scale_eval, const_eval, right] at u
    change _ ≤ pair P g + E * (_ + pair P (fun x => ‖x‖)) at u
    apply le_of_mul_le_mul_right _ hz
    have w := mul_le_mul_of_nonneg_left (first hp) hz.le
    linarith only [u,b,mul_le_mul_of_nonneg_left f hE,mul_le_mul_of_nonneg_left w hE]
  have hi : C ≤ (r*C + E*(2+r))/2 := csInf_le ⟨0,fun _ hh => hh.1⟩ improve
  have h2 : r^2 = 2 := rt2
  apply (best L h).trans
  apply mul_le_mul_of_nonneg_right _ (mp L h)
  change C ≤ (3 + 2*r)*E
  have hh : r < 2 := by nlinarith
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
  linarith [congrArg (fun t : ℝ => t * E) h2]

/-- Encode the barycenter and the remaining error budget simultaneously.
The vertical-axis inequality is exactly the centered estimate. -/
def cone (g : V → ℝ) (E : ℝ) : ConvexCone ℝ (V × ℝ) where
  carrier := {p | ∃ L : Law V, Moments L p.1 ∧ p.2 = K*E*mass L - L g}
  add_mem' := by
    rintro x ⟨L,h,r⟩ y ⟨P,k,s⟩
    refine ⟨L+P,⟨fun f g a => add_le_add (h.mono f g a) (k.mono f g a),?_,?_⟩,?_⟩
    · intro a
      rw [LinearMap.add_apply, h.mean, k.mean, Prod.fst_add, inner_add_right]
    · exact congrArg₂ (· + ·) h.energy k.energy
    · simp only [Prod.snd_add,r,s,mass,LinearMap.add_apply]; ring
  smul_mem' := by
    rintro c hc x ⟨L,h,r⟩
    refine ⟨c • L,⟨fun f g a => mul_le_mul_of_nonneg_left (h.mono f g a) hc.le,?_,?_⟩,?_⟩
    · intro a
      simp only [LinearMap.smul_apply, h.mean, Prod.smul_fst, real_inner_smul_right, smul_eq_mul]
    · exact congrArg (fun t : ℝ => c*t) h.energy
    · simp only [Prod.smul_snd,r,mass,LinearMap.smul_apply,smul_eq_mul]; ring


lemma atom {g : V → ℝ} (hom : ∀ (c : ℝ) x, g (c • x) = c * g x)
    (E : ℝ) (x : V) : (x,K*E*‖x‖ - g x) ∈ cone g E := by
  let u := ‖x‖⁻¹ • x
  let L : Law V := { toFun := fun f => ‖x‖ * f u
                     map_add' := by intros; simp [mul_add]
                     map_smul' := by intros; simp; ring }
  have iden : ‖x‖ • u = x := by
    by_cases hx : x = 0
    · simp [hx]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
  refine ⟨L,⟨fun f k a => mul_le_mul_of_nonneg_left (a u) (norm_nonneg x),?_,?_⟩,?_⟩
  · intro a
    change ‖x‖ * ⟪a,u⟫ = ⟪a,x⟫
    rw [← real_inner_smul_right,iden]
  · change ‖x‖ * ‖u‖^2 = ‖x‖ * 1
    by_cases hx : x = 0
    · simp [hx]
    rw [show ‖u‖ = 1 from by
      rw [show u = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)], one_pow]
  · change K*E*‖x‖ - g x = K*E*(‖x‖ * 1) - ‖x‖ * g u
    rw [← hom,iden,mul_one]

theorem scalar {g : V → ℝ} {E A : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ A)
    (hg : ∀ x, g x ≤ A * ‖x‖)
    (hom : ∀ (c : ℝ) x, g (c • x) = c * g x)
    (add : ∀ x y, |g (x+y) - g x - g y| ≤ E * (‖x‖ + ‖y‖ + ‖x+y‖)) :
    ∃ l : V →ₗ[ℝ] ℝ, ∀ x, |g x - l x| ≤ K * E * ‖x‖ := by
  let p := (0 : V →ₗ[ℝ] ℝ).toPMap ⊥
  let f := p.coprod (LinearMap.id.toPMap ⊤)
  have pos : ∀ x : f.domain, x.val ∈ cone g E → 0 ≤ f x := by
    rintro ⟨⟨x,t⟩,hx⟩ ⟨L,h,e⟩
    have hz : x = 0 := hx.1
    subst x
    have u := centered hE ha hg hom add h
    change t = _ at e
    change 0 ≤ (0:ℝ) + t
    linarith
  have dense : ∀ y : V × ℝ, ∃ x : f.domain, x.val + y ∈ cone g E := by
    rintro ⟨x,t⟩
    refine ⟨⟨(0,K*E*‖x‖ - g x - t),⟨p.domain.zero_mem,trivial⟩⟩,?_⟩
    simpa using atom hom E x
  obtain ⟨G,he,hp⟩ := riesz_extension _ f pos dense
  have fix (t : ℝ) : G (0,t) = t :=
    (he ⟨(0,t),⟨p.domain.zero_mem,trivial⟩⟩).trans (zero_add t)
  let l := G.comp (inl ℝ V ℝ)
  have bound (x : V) : g x - l x ≤ K*E*‖x‖ := by
    have h := hp _ (atom hom E x)
    rw [show (x,K*E*‖x‖ - g x) = (x,(0:ℝ)) + (0,K*E*‖x‖ - g x) by simp,
      map_add, fix] at h
    change g x - G (x,0) ≤ _
    linarith
  refine ⟨l,fun x => abs_le.mpr ⟨?_,bound x⟩⟩
  have h := bound (-x)
  have e := hom (-1) x
  rw [neg_one_smul,neg_one_mul] at e
  rw [e,map_neg,norm_neg] at h
  linarith

theorem scalar_sphere {g : V → ℝ} {E A : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ A)
    (hg : ∀ x, ‖x‖ = 1 → |g x| ≤ A)
    (hom : ∀ (c : ℝ) x, g (c • x) = c * g x)
    (add : ∀ x y, |g (x+y) - g x - g y| ≤ E * (‖x‖ + ‖y‖ + ‖x+y‖)) :
    ∃ l : V →ₗ[ℝ] ℝ, ∀ x, |g x - l x| ≤ K * E * ‖x‖ := by
  apply scalar hE ha _ hom add
  intro x
  by_cases hx : x = 0
  · have hz := hom 0 x
    simp only [zero_smul,zero_mul] at hz
    simp [hx,hz]
  have hp := norm_pos_iff.mpr hx
  have u := hg (‖x‖⁻¹ • x) (by rw [norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
  rw [hom] at u
  exact (div_le_iff₀ hp).mp (by rw [div_eq_inv_mul]; exact (abs_le.mp u).2)

lemma polarization {s plus minus p q b E : ℝ} (hs : 0 ≤ s)
    (hp : |plus-p| ≤ 2*E) (hm : |minus-q| ≤ 2*E)
    (hb : s*(p-q) = 4*b) : |s*(plus-minus)/4-b| ≤ E*s := by
  have u := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hs
  have v := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 hs
  have w := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 hs
  have z := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 hs
  rw [abs_le]
  constructor <;> linarith

theorem axis_linear {g : V → ℝ} {E A : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ A)
    (hg : ∀ x, g x ≤ A * ‖x‖)
    (hom : ∀ (c : ℝ) x, g (c • x) = c * g x)
    (localFit : ∀ y z, ∃ b : V →ₗ[ℝ] ℝ, ∀ v, v = y ∨ v = z ∨ v = y+z →
      |g v - b v| ≤ E * ‖v‖) :
    ∃ l : V →ₗ[ℝ] ℝ, ∀ v b, |g v - b| ≤ E * ‖v‖ →
      |b - l v| ≤ cross * E * ‖v‖ := by
  have add (y z : V) : |g (y+z) - g y - g z| ≤ E * (‖y‖ + ‖z‖ + ‖y+z‖) := by
    obtain ⟨b,h⟩ := localFit y z
    have u := abs_le.mp (h y (.inl rfl))
    have v := abs_le.mp (h z (.inr (.inl rfl)))
    have w := abs_le.mp (h (y+z) (.inr (.inr rfl)))
    rw [map_add] at w
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨l,h⟩ := scalar hE ha hg hom add
  refine ⟨l,fun v b hb => ?_⟩
  have hc : cross = K+1 := by unfold cross K; ring
  rw [hc,abs_le]
  constructor <;> linarith [abs_le.mp hb,abs_le.mp (h v)]


/-- D evaluates the original function at the axis plus a tail vector. -/
def polar (D : V → ℝ) (x : V) :=
  ‖x‖ * (D (‖x‖⁻¹ • x) - D (-(‖x‖⁻¹ • x))) / 4

lemma polar_hom (D : V → ℝ) (c : ℝ) (x : V) :
    polar D (c • x) = c * polar D x := by
  unfold polar
  rw [norm_smul, Real.norm_eq_abs, mul_inv, smul_smul]
  rcases lt_trichotomy c 0 with h|h|h
  · rw [abs_of_neg h, inv_neg,
      show -c⁻¹ * ‖x‖⁻¹ * c = -‖x‖⁻¹ by rw [neg_mul,neg_mul,mul_right_comm,inv_mul_cancel₀ h.ne,one_mul],
      neg_smul, neg_neg]
    ring
  · simp [h]
  · rw [abs_of_pos h, show c⁻¹ * ‖x‖⁻¹ * c = ‖x‖⁻¹ by rw [mul_right_comm,inv_mul_cancel₀ h.ne',one_mul]]
    ring

def Fit (D : V → ℝ) (E : ℝ) (v : V) (b : ℝ) : Prop :=
  ∃ p q, |D (‖v‖⁻¹ • v) - p| ≤ 2*E ∧ |D (-(‖v‖⁻¹ • v)) - q| ≤ 2*E ∧
    ‖v‖ * (p-q) = 4*b

lemma Fit.bound {D : V → ℝ} {E b : ℝ} {v : V} (h : Fit D E v b) :
    |polar D v - b| ≤ E * ‖v‖ := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  exact polarization (norm_nonneg _) hp hq he

theorem uniform_axis {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    {D : V → ℝ} {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (hd : ∀ v, ‖v‖ ≤ 1 → |D v| ≤ 2*A)
    (fit : ∀ y z, ∃ b : V →ₗ[ℝ] ℝ, ∀ v, v = y ∨ v = z ∨ v = y+z → Fit D E v (b v)) :
    ∃ l : V →ₗ[𝕜] 𝕜, ∀ (a : 𝕜) (y : V) (b : ℝ),
      Fit D E (a • y) b → |b - RCLike.re (a*l y)| ≤ cross*E*(‖a‖*‖y‖) := by
  have h (x : V) : polar D x ≤ A * ‖x‖ := by
    have hu : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      by_cases hx : x = 0
      · simp [hx]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have u := (abs_le.mp (hd _ hu)).2
    have v := (abs_le.mp (hd (-(‖x‖⁻¹ • x)) (by rwa [norm_neg]))).1
    unfold polar
    linarith [mul_le_mul_of_nonneg_left u (norm_nonneg x),
      mul_le_mul_of_nonneg_left v (norm_nonneg x)]
  have localFit (y z : V) : ∃ b : V →ₗ[ℝ] ℝ, ∀ v, v = y ∨ v = z ∨ v = y+z →
      |polar D v - b v| ≤ E * ‖v‖ := by
    obtain ⟨b,hb⟩ := fit y z
    exact ⟨b, fun v hv => (hb v hv).bound⟩
  obtain ⟨l,hl⟩ := axis_linear he ha h (polar_hom D) localFit
  refine ⟨l.extendTo𝕜',fun a y b hb => ?_⟩
  have u := hl _ _ hb.bound
  rw [norm_smul] at u
  rw [← smul_eq_mul, ← map_smul, LinearMap.extendTo𝕜'_apply_re]
  exact u

def charge (s t : ℝ) := 2*(s^2+t^2)+2*cross*s*t

lemma single_axis {s t E F f y a d b l : ℝ}
    (h : |F - (s^2*a+d+2*b)| ≤ E*(s^2+t^2))
    (hf : |f-a| ≤ E) (hy : |y-d| ≤ E*t^2)
    (hb : |b-l| ≤ cross*E*(s*t)) :
    |F - (s^2*f + 2*l) - y| ≤ E*charge s t := by
  have u := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 (sq_nonneg s)
  have v := mul_le_mul_of_nonneg_left (abs_le.mp hf).2 (sq_nonneg s)
  unfold charge
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h, abs_le.mp hy, abs_le.mp hb]

/-- The linear map is chosen before the coefficient, tail and local model. -/
theorem axis_estimate {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    {D : V → ℝ} {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (hd : ∀ v, ‖v‖ ≤ 1 → |D v| ≤ 2*A)
    (fit : ∀ y z, ∃ b : V →ₗ[ℝ] ℝ, ∀ v, v = y ∨ v = z ∨ v = y+z → Fit D E v (b v)) :
    ∃ l : V →ₗ[𝕜] 𝕜, ∀ (a : 𝕜) (y : V) (F f Y p q b : ℝ),
      Fit D E (star a • y) b →
      |F - (‖a‖^2*p+q+2*b)| ≤ E*(‖a‖^2+‖y‖^2) →
      |f-p| ≤ E → |Y-q| ≤ E*‖y‖^2 →
      |F - (‖a‖^2*f + 2*RCLike.re (star a*l y)) - Y| ≤ E*charge ‖a‖ ‖y‖ := by
  obtain ⟨l,h⟩ := uniform_axis (𝕜 := 𝕜) ha he hd fit
  refine ⟨l,fun a y F f Y p q b hb hF hf hy => ?_⟩
  have u := h (star a) y b hb
  rw [norm_star] at u
  exact single_axis hF hf hy u

lemma cross_sq : cross^2 ≤ 195/4 := by
  have h : Real.sqrt 2 ≤ 3/2 := by nlinarith [rt2]
  unfold cross
  nlinarith [rt2]

lemma complete_square {B C : ℝ} (s t : ℝ) (hp : 2 < C)
    (det : 195/4 ≤ (C-2)*(C-2-B)) :
    charge s t + B*t^2 ≤ C*(s^2+t^2) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  unfold charge
  linarith only [sq_nonneg ((C-2)*s-cross*t),
    mul_le_mul_of_nonneg_right (cross_sq.trans det) (sq_nonneg t)]

lemma three_charges (a b c x y z : ℝ)
    (hx : x^2 = b^2+y^2) (hy : y^2 = c^2+z^2) :
    charge a x + charge b y + charge c z + z^2 ≤ 20*(a^2+x^2) := by
  linarith only [hx,hy,
    complete_square (B:=1) (C:=19/2) c z (by norm_num) (by norm_num),
    complete_square (B:=19/2) (C:=61/4) b y (by norm_num) (by norm_num),
    complete_square (B:=61/4) (C:=20) a x (by norm_num) (by norm_num)]

theorem three_axes {a b c x y z E u v w r tail p q s : ℝ}
    (hE : 0 ≤ E) (hx : x^2 = b^2+y^2) (hy : y^2 = c^2+z^2)
    (h1 : |u-p-v| ≤ E*charge a x) (h2 : |v-q-w| ≤ E*charge b y)
    (h3 : |w-s-r| ≤ E*charge c z) (ht : |r-tail| ≤ E*z^2) :
    |u-(p+q+s)-tail| ≤ 20*E*(a^2+x^2) := by
  have h := mul_le_mul_of_nonneg_left (three_charges a b c x y z hx hy) hE
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3,abs_le.mp ht]

open Finset

/-- Input to a round. The final tail may include the last local quadratic form. -/
structure Round (u q tail M : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  v : ℝ
  w : ℝ
  r : ℝ
  p₁ : ℝ
  p₂ : ℝ
  p₃ : ℝ
  pieces : q = p₁+p₂+p₃
  unit : a^2+x^2 ≤ 1
  split₁ : x^2 = b^2+y^2
  split₂ : y^2 = c^2+z^2
  firstAxis : |u-p₁-v| ≤ 2*M*charge a x
  secondAxis : |v-p₂-w| ≤ 2*M*charge b y
  thirdAxis : |w-p₃-r| ≤ 2*M*charge c z
  finish : |r-tail| ≤ 2*M*z^2

lemma round_bound {u q tail M : ℝ} (hm : 0 ≤ M) (R : Round u q tail M) :
    |u-q-tail| ≤ 40*M := by
  rw [R.pieces]
  have h := three_axes (by linarith : 0 ≤ 2*M) R.split₁ R.split₂
    R.firstAxis R.secondAxis R.thirdAxis R.finish
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left R.unit hm])

theorem telescope (n : ℕ) (F Q M : ℕ → ℝ)
    (hm : ∀ j < n, 0 ≤ M j)
    (rounds : ∀ j < n, Round (F j) (Q j) (F (j+1)) (M j)) :
    |F 0 - ((∑ j ∈ range n, Q j) + F n)| ≤ 40 * ∑ j ∈ range n, M j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))
      (fun j hj => rounds j (Nat.lt_succ_of_lt hj))
    have b := round_bound (hm n n.lt_succ_self) (rounds n n.lt_succ_self)
    rw [sum_range_succ,sum_range_succ,abs_le]
    constructor <;> linarith [abs_le.mp a,abs_le.mp b]

lemma greedy_loss {n : ℕ} (hn : 0 < n) {M w : ℕ → ℝ} {η : ℝ}
    (h : ∀ j < n, M j - w j ≤ η / n) :
    ∑ j ∈ range n, M j ≤ (∑ j ∈ range n, w j) + η := by
  have a := sum_le_sum (s := range n) (fun j hj => h j (mem_range.mp hj))
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)] at a
  linarith

variable {X : Type*}

def errors (f : X → ℝ) (Q : Submodule ℝ (X → ℝ)) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ q ∈ Q, ∀ x, |f x - q x| ≤ e}

def distance (f : X → ℝ) (Q : Submodule ℝ (X → ℝ)) := sInf (errors f Q)

/-- A packing records simultaneous choices of two bases per orthogonal block. -/
structure Packing where
  size : ℕ
  high : ℕ → ℝ
  low : ℕ → ℝ

def Packing.score (p : Packing) := ∑ j ∈ range p.size, (p.high j - p.low j)

def budget (family : Set Packing) := sSup (Packing.score '' family)

def halfWidth (totals : Set ℝ) := (sSup totals - sInf totals)/2

theorem glue {family : Set Packing} {totals : Set ℝ}
    (ha : BddAbove totals) (hb : BddBelow totals)
    (assemble : ∀ p ∈ family, ∃ t : ℝ,
      (∑ j ∈ range p.size, p.high j) + t ∈ totals ∧
      (∑ j ∈ range p.size, p.low j) + t ∈ totals) :
    ∀ r ∈ Packing.score '' family, r ≤ 2 * halfWidth totals := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨t,u,v⟩ := assemble p hp
  unfold Packing.score halfWidth
  rw [sum_sub_distrib]
  linarith [le_csSup ha u,csInf_le hb v]

structure Peeling (f : X → ℝ) (Q : Submodule ℝ (X → ℝ))
    (family : Set Packing) (η : ℝ) where
  pack : Packing
  valid : pack ∈ family
  count : 0 < pack.size
  M : ℕ → ℝ
  nonneg : ∀ j < pack.size, 0 ≤ M j
  near : ∀ j < pack.size, M j - (pack.high j - pack.low j) ≤ η / pack.size
  residual : ℕ → X → ℝ
  start : residual 0 = f
  parts : ℕ → X → ℝ
  forms : ∀ j < pack.size, parts j ∈ Q
  last : residual pack.size ∈ Q
  rounds : ∀ x j, j < pack.size →
    Round (residual j x) (parts j x) (residual (j+1) x) (M j)

theorem forty_eighty {f : X → ℝ} {Q : Submodule ℝ (X → ℝ)}
    {family : Set Packing} {totals : Set ℝ}
    (ha : BddAbove totals) (hb : BddBelow totals)
    (assemble : ∀ p ∈ family, ∃ t : ℝ,
      (∑ j ∈ range p.size, p.high j) + t ∈ totals ∧
      (∑ j ∈ range p.size, p.low j) + t ∈ totals)
    (peel : ∀ η : ℝ, 0 < η → Nonempty (Peeling f Q family η)) :
    distance f Q ≤ 40 * budget family ∧ 40 * budget family ≤ 80 * halfWidth totals := by
  have upper := glue ha hb assemble
  have bound : BddAbove (Packing.score '' family) := ⟨_,upper⟩
  constructor
  · by_contra! h
    let η := (distance f Q - 40 * budget family) / 80
    obtain ⟨P⟩ := peel η (by unfold η; linarith)
    let n := P.pack.size
    let q := (∑ j ∈ range n, P.parts j) + P.residual n
    have hq : q ∈ Q := Q.add_mem (Q.sum_mem (fun j hj =>
      P.forms j (mem_range.mp hj))) P.last
    have he : 40 * (∑ j ∈ range n, P.M j) ∈ errors f Q := by
      refine ⟨mul_nonneg (by norm_num) (sum_nonneg (fun j hj =>
        P.nonneg j (mem_range.mp hj))),q,hq,fun x => ?_⟩
      have u := telescope n (fun j => P.residual j x) (fun j => P.parts j x)
        P.M P.nonneg (P.rounds x)
      simpa only [q,Pi.add_apply,Finset.sum_apply,P.start] using u
    have d : distance f Q ≤ 40 * (∑ j ∈ range n, P.M j) :=
      csInf_le ⟨0,fun _ hx => hx.1⟩ he
    have g : (∑ j ∈ range n, P.M j) ≤ P.pack.score + η :=
      greedy_loss P.count (w := fun j => P.pack.high j - P.pack.low j) P.near
    have b : P.pack.score ≤ budget family := le_csSup bound ⟨_,P.valid,rfl⟩
    unfold η at g
    linarith
  · obtain ⟨P⟩ := peel 1 zero_lt_one
    have h : budget family ≤ 2 * halfWidth totals :=
      csSup_le ⟨_,P.pack,P.valid,rfl⟩ upper
    linarith

end ProjectiveMomentLifting.Budget
