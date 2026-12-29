import ProjectiveMomentLifting.Triangles

noncomputable section
open Finset ComplexConjugate
namespace ProjectiveMomentLifting.Quotient
open ProjectiveMomentLifting.Triangles

variable {K : Type*} [RCLike K] {d : ℕ}

def embed : K →+* ℂ where
  toFun x := ⟨RCLike.re x, RCLike.im x⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp
  map_mul' x y := by apply Complex.ext <;> simp [RCLike.mul_re,RCLike.mul_im,add_comm]

theorem embed_real (x : ℝ) : embed (x : K) = (x : ℂ) := by
  apply Complex.ext <;> simp [embed]

theorem embed_conj (x : K) : embed (conj x) = conj (embed x) := by
  apply Complex.ext <;> simp [embed]

theorem embed_norm (x : K) : ‖embed x‖ = ‖x‖ := by
  have a : ‖embed x‖^2 = ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,RCLike.norm_sq_eq_def]
    rfl
  nlinarith [norm_nonneg (embed x),norm_nonneg x]

theorem embed_continuous : Continuous (embed : K → ℂ) := by
  have a : (embed : K → ℂ) = fun x => (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [embed]
  rw [a]
  exact (Complex.continuous_ofReal.comp RCLike.continuous_re).add
    ((Complex.continuous_ofReal.comp RCLike.continuous_im).mul continuous_const)

abbrev Vec (K : Type*) (d : ℕ) := Fin d → K
abbrev Square (K : Type*) (d : ℕ) := Fin d → Vec K d

def UnitVec (x : Vec K d) : Prop := ∑ i, ‖x i‖^2 = 1

def Gram (U : Square K d) : Prop :=
  ∀ a b, ∑ i, U i a * conj (U i b) = if a = b then 1 else 0

/-- Both Gram identities are explicit, so every tested row is a unit vector. -/
def Basis (U : Square K d) : Prop := Gram U ∧ Gram (fun i j => U j i)

theorem row_unit {U : Square K d} (hu : Basis U) (i : Fin d) : UnitVec (U i) := by
  have h := hu.2 i i
  rw [if_pos rfl] at h
  have h' := congrArg RCLike.re h
  simpa [UnitVec,RCLike.mul_re,RCLike.norm_sq_eq_def] using h'

def Q (A : Square K d) (x : Vec K d) : ℝ :=
  RCLike.re (∑ i, conj (x i) * ∑ j, A i j * x j)

def witness (a b : Fin d) (x : Vec K d) := f (embed (x a),embed (x b))

theorem witness_continuous (a b : Fin d) : Continuous (witness (K := K) a b) :=
  continuous_f.comp ((embed_continuous.comp (continuous_apply a)).prodMk
    (embed_continuous.comp (continuous_apply b)))

theorem witness_phase (a b : Fin d) (x : Vec K d) (w : K) (hw : ‖w‖ = 1) :
    witness a b (fun i => w * x i) = witness a b x := by
  simp only [witness,map_mul]
  exact phase (embed (x a),embed (x b)) (embed w) ((embed_norm w).trans hw)

theorem basis_bound {a b : Fin d} (hab : a ≠ b) {U : Square K d} (hu : Basis U) :
    |∑ i, witness a b (U i)| ≤ 2 := by
  apply all_unitary (s := univ) (fun i j => embed (U i j)) _ hab
  intro i j
  have h := congrArg (embed : K → ℂ) (hu.1 i j)
  simpa only [map_sum,map_mul,embed_conj,apply_ite embed,map_one,map_zero] using h

def plane (a b : Fin d) (x y : ℝ) : Vec K d :=
  fun i => if i = a then (x : K) else if i = b then (y : K) else 0

theorem plane_sum {a b : Fin d} (hab : a ≠ b) (x y : ℝ)
    {M : Type*} [AddCommMonoid M] (G : Fin d → K → M) (hg : ∀ i, G i 0 = 0) :
    (∑ i, G i (plane a b x y i)) = G a x + G b y := by
  have he (i : Fin d) : G i (plane a b x y i) =
      (if i = a then G a x else 0) + (if i = b then G b y else 0) := by
    by_cases hi : i = a
    · subst i; simp [plane,hab]
    by_cases hj : i = b
    · subst i; simp [plane,hi]
    simp [plane,hi,hj,hg]
  simp [he,sum_add_distrib]

theorem plane_unit {a b : Fin d} (hab : a ≠ b) {x y : ℝ} (h : x^2 + y^2 = 1) :
    UnitVec (plane (K := K) a b x y) := by
  unfold UnitVec
  rw [plane_sum hab x y (fun _ (z : K) => ‖z‖^2) (by simp)]
  simpa [RCLike.norm_ofReal] using h

theorem plane_value {a b : Fin d} (hab : a ≠ b) (x y : ℝ) :
    witness a b (plane (K := K) a b x y) = f (realRow x y) := by
  simp [witness,plane,hab.symm,embed_real,realRow]

theorem plane_quad {a b : Fin d} (hab : a ≠ b) (A : Square K d) (x y : ℝ) :
    Q A (plane a b x y) = RCLike.re (A a a) * x^2 + RCLike.re (A b b) * y^2 +
      (RCLike.re (A a b) + RCLike.re (A b a)) * x * y := by
  have hh (i : Fin d) := plane_sum hab x y (fun j z => A i j * z) (by simp)
  unfold Q
  simp_rw [hh]
  rw [plane_sum hab x y (fun i (z : K) => conj z * (A i a * x + A i b * y)) (by simp)]
  simp [RCLike.mul_re,RCLike.mul_im]
  ring

theorem full_lower {a b : Fin d} (hab : a ≠ b) (A : Square K d) {R : ℝ}
    (fit : ∀ x, UnitVec x → |witness a b x - Q A x| ≤ R) : 3 ≤ R := by
  let q := quad (RCLike.re (A a a)) (RCLike.re (A b b))
    ((RCLike.re (A a b) + RCLike.re (A b a))/2) 0
  have eq (x y : ℝ) : Q A (plane a b x y) = q (realRow x y) := by
    rw [plane_quad hab]
    simp [q,quad,realRow,Y,cross]
    ring
  have bound (x y : ℝ) (hp : p (realRow x y) = 1) :
      |f (realRow x y) - q (realRow x y)| ≤ R := by
    rw [real_mass] at hp
    have h := fit _ (plane_unit hab hp)
    rwa [plane_value hab,eq] at h
  have he : plus q = minus q := (covariance _ _ _ _).1.trans (covariance _ _ _ _).2.symm
  have hf := gap_f
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := unit_rows
  unfold gap plus minus at hf
  unfold plus minus at he
  simp only [a0,a1,a2,b0,b1,b2] at hf he h₁ h₂ h₃ h₄ h₅ h₆
  linarith only [hf,he,(abs_le.mp (bound _ _ h₁)).2,(abs_le.mp (bound _ _ h₂)).2,
    (abs_le.mp (bound _ _ h₃)).2,(abs_le.mp (bound _ _ h₄)).1,
    (abs_le.mp (bound _ _ h₅)).1,(abs_le.mp (bound _ _ h₆)).1]

theorem witness_bound {a b : Fin d} (hab : a ≠ b) {x : Vec K d} (hx : UnitVec x) :
    |witness a b x| ≤ 3 := by
  have h : p (embed (x a),embed (x b)) ≤ 1 := by
    simp only [p,embed_norm]
    calc
      _ = ∑ i ∈ ({a,b} : Finset (Fin d)), ‖x i‖ ^ 2 := by simp [hab]
      _ ≤ ∑ i, ‖x i‖ ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = 1 := hx
  exact f_bound h

theorem full_distance (K : Type*) [RCLike K] {a b : Fin d} (hab : a ≠ b) :
    IsLeast {R : ℝ | ∃ A : Square K d, ∀ x, UnitVec x → |witness a b x - Q A x| ≤ R} 3 := by
  constructor
  · refine ⟨fun _ _ => 0,fun x hx => ?_⟩
    simpa [Q] using witness_bound hab hx
  · rintro R ⟨A,h⟩
    exact full_lower hab A h


def delta (i j : Fin d) : K := if i = j then 1 else 0
def scale : K := ((Real.sqrt (1/2) : ℝ) : K)

def rotate (b c : Fin d) : Square K d := fun i j =>
  if i = b then scale * (delta b j + delta c j)
  else if i = c then scale * (delta b j - delta c j)
  else delta i j

theorem scale_eq : (scale : K) * scale + scale * scale = 1 := by
  unfold scale
  rw [← RCLike.ofReal_mul, ← RCLike.ofReal_add,← sq,Real.sq_sqrt (by norm_num)]
  norm_num

theorem preserve (u v w z : K) :
    scale * (u + v) * conj (scale * (w + z)) +
    scale * (u - v) * conj (scale * (w - z)) = u * conj w + v * conj z := by
  have he : conj (scale : K) = scale := RCLike.conj_ofReal _
  rw [map_mul,map_mul,map_add,map_sub,he]
  calc
    _ = (scale * scale + scale * scale) * (u * conj w + v * conj z) := by ring
    _ = _ := by rw [scale_eq,one_mul]

theorem rotate_gram (K : Type*) [RCLike K] {b c : Fin d} (hbc : b ≠ c) :
    Gram (rotate (K := K) b c) := by
  intro j k
  let G := fun i => rotate (K := K) b c i j * conj (rotate b c i k)
  let H := fun i => delta (K := K) i j * conj (delta i k)
  have hb : b ∈ (univ : Finset (Fin d)) := mem_univ _
  have hc : c ∈ univ.erase b := mem_erase.mpr ⟨hbc.symm,mem_univ _⟩
  have hr : ∑ i ∈ (univ.erase b).erase c, G i = ∑ i ∈ (univ.erase b).erase c, H i := by
    apply sum_congr rfl
    intro i hi
    simp only [mem_erase] at hi
    simp [G,H,rotate,hi.1,hi.2.1]
  have hp : G c + G b = H c + H b := by
    rw [add_comm,add_comm (H c)]
    simp only [G,H,rotate,if_pos rfl,if_neg hbc.symm]
    exact preserve _ _ _ _
  have ht : ∑ i, H i = if j = k then 1 else 0 := by
    simp [H,delta,ite_mul,eq_comm]
  change ∑ i, G i = _
  rw [← ht,← sum_erase_add _ G hb,← sum_erase_add _ H hb,← sum_erase_add _ G hc,
    ← sum_erase_add _ H hc,hr,add_assoc,add_assoc,hp]

theorem rotate_symm (K : Type*) [RCLike K] {b c : Fin d} (hbc : b ≠ c)
    (i j : Fin d) : rotate (K := K) b c i j = rotate b c j i := by
  by_cases hi : i = b
  · subst i
    by_cases hj : j = c
    · subst j; simp [rotate,delta,hbc,hbc.symm]
    by_cases hj' : j = b
    · subst j; rfl
    simp [rotate,delta,hj,Ne.symm hj,hj',Ne.symm hj']
  by_cases hi' : i = c
  · subst i
    by_cases hj : j = b
    · subst j; simp [rotate,delta,hbc,hbc.symm]
    by_cases hj' : j = c
    · subst j; rfl
    simp [rotate,delta,hj,Ne.symm hj,hj',Ne.symm hj',hi]
  by_cases hj : j = b
  · subst j; simp [rotate,delta,hi,hi',Ne.symm hi,Ne.symm hi']
  by_cases hj' : j = c
  · subst j; simp [rotate,delta,hi,hi',Ne.symm hi,Ne.symm hi',hbc.symm]
  simp [rotate,delta,hi,hi',hj,hj',eq_comm]

theorem rotate_basis (K : Type*) [RCLike K] {b c : Fin d} (hbc : b ≠ c) :
    Basis (rotate (K := K) b c) := by
  have he : (fun i j => rotate (K := K) b c j i) = rotate b c := by
    funext i j
    exact rotate_symm K hbc j i
  exact ⟨rotate_gram K hbc,he.symm ▸ rotate_gram K hbc⟩

theorem project_rotate {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (K : Type*) [RCLike K] (i : Fin d) :
    (embed (rotate (K := K) b c i a),embed (rotate (K := K) b c i b)) =
      splitRows a b c e (vertical (1/2)) (vertical (1/2)) i := by
  by_cases ha : i = a
  · subst i
    simp [rotate,delta,hab,hac,splitRows,e,a0,realRow]
  by_cases hb : i = b
  · subst i
    simp [rotate,delta,ha,hbc.symm,splitRows,vertical,realRow,scale,embed_real,hac.symm]
  by_cases hc : i = c
  · subst i
    simp [rotate,delta,ha,hb,hab.symm,splitRows,vertical,realRow,scale,embed_real]
  simp [rotate,delta,ha,hb,hc,splitRows]

theorem sharp_plus (K : Type*) [RCLike K] {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ i, witness a b (rotate (K := K) b c i) = 2 := by
  simp only [witness,project_rotate hab hac hbc K]
  rw [split_sum f f_zero (mem_univ a) (by simp [hab.symm] : b ∈ univ.erase a)
    (by simp [hac.symm,hbc.symm] : c ∈ (univ.erase a).erase b), f_e,
    (axes (a := 1/2) (by norm_num) (by norm_num)).2]
  norm_num

theorem sharp_minus (K : Type*) [RCLike K] {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ i, witness a b (rotate (K := K) a c i) = -2 := by
  have h (i : Fin d) :
      (embed (rotate (K := K) a c i a),embed (rotate (K := K) a c i b)) =
        splitRows b a c (turn e) (horizontal (1/2)) (horizontal (1/2)) i := by
    have hp := congrArg Prod.swap (project_rotate hab.symm hbc hac K i)
    simpa [splitRows,apply_ite Prod.swap,turn,e,a0,realRow,horizontal,vertical] using hp
  simp only [witness,h]
  rw [split_sum f f_zero (mem_univ b) (by simp [hab] : a ∈ univ.erase b)
    (by simp [hbc.symm,hac.symm] : c ∈ (univ.erase b).erase a), f_turn_e,
    (axes (a := 1/2) (by norm_num) (by norm_num)).1]
  norm_num

def Radii (F : Vec K d → ℝ) : Set ℝ :=
  {R | ∃ m : ℝ, ∀ U : Square K d, Basis U → |(∑ i, F (U i)) - m| ≤ R}

theorem full_delta (K : Type*) [RCLike K] {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsLeast (Radii (witness (K := K) a b)) 2 := by
  constructor
  · exact ⟨0,fun U hu => by simpa using basis_bound hab hu⟩
  · rintro R ⟨m,hm⟩
    have hp := (abs_le.mp (hm _ (rotate_basis K hbc))).2
    have hn := (abs_le.mp (hm _ (rotate_basis K hac))).1
    rw [sharp_plus K hab hac hbc] at hp
    rw [sharp_minus K hab hac hbc] at hn
    linarith

/-- Only the values and the topology on the unit sphere enter the fit.
Allowing all matrices in the real part of the quadratic form includes
the symmetric and Hermitian cases. -/
def Fits (K : Type*) [RCLike K] (d : ℕ) (C : ℝ) : Prop :=
  ∀ F : Vec K d → ℝ, ContinuousOn F {x | UnitVec x} →
    (∀ x, UnitVec x → ∀ w : K, ‖w‖ = 1 → F (fun i => w * x i) = F x) →
    ∀ R : ℝ, IsLeast (Radii F) R → 0 < R →
    ∃ A : Square K d, ∀ x, UnitVec x → |F x - Q A x| ≤ C * R

theorem quotient_lower (K : Type*) [RCLike K] (hd : 3 ≤ d) {C : ℝ}
    (fit : Fits K d C) : 3 / 2 ≤ C := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  let c : Fin d := ⟨2,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  obtain ⟨A,hA⟩ := fit (witness a b) (witness_continuous a b).continuousOn
    (fun x _ w hw => witness_phase a b x w hw) 2 (full_delta K hab hac hbc) (by norm_num)
  linarith [full_lower hab A hA]

theorem real_lower (hd : 3 ≤ d) {C : ℝ} (fit : Fits ℝ d C) : 3 / 2 ≤ C :=
  quotient_lower ℝ hd fit

theorem complex_lower (hd : 3 ≤ d) {C : ℝ} (fit : Fits ℂ d C) : 3 / 2 ≤ C :=
  quotient_lower ℂ hd fit

def Hermitian (A : Square K d) : Prop := ∀ i j, A i j = conj (A j i)

def Errors (F : Vec K d → ℝ) : Set ℝ :=
  {R | ∃ A : Square K d, Hermitian A ∧ ∀ x, UnitVec x → |F x - Q A x| ≤ R}

theorem hermitian_distance (K : Type*) [RCLike K] {a b : Fin d} (hab : a ≠ b) :
    IsLeast (Errors (witness (K := K) a b)) 3 := by
  constructor
  · refine ⟨fun _ _ => 0,by simp [Hermitian],fun x hx => ?_⟩
    simpa [Q] using witness_bound hab hx
  · rintro R ⟨A,_,h⟩
    exact full_lower hab A h

theorem quotient_infimum (K : Type*) [RCLike K] (hd : 3 ≤ d) {C : ℝ}
    (estimate : ∀ F : Vec K d → ℝ, ContinuousOn F {x | UnitVec x} →
      (∀ x, UnitVec x → ∀ w : K, ‖w‖ = 1 → F (fun i => w * x i) = F x) →
      0 < sInf (Radii F) → sInf (Errors F) ≤ C * sInf (Radii F)) : 3 / 2 ≤ C := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  let c : Fin d := ⟨2,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  have h := estimate (witness a b) (witness_continuous a b).continuousOn
    (fun x _ w hw => witness_phase a b x w hw)
  rw [(full_delta K hab hac hbc).csInf_eq,(hermitian_distance K hab).csInf_eq] at h
  linarith [h (by norm_num)]

end ProjectiveMomentLifting.Quotient
