import ProjectiveMomentLifting.Extrema

noncomputable section
open Finset ComplexConjugate
namespace ProjectiveMomentLifting.Slopes
open Triangles Quotient

variable {K : Type*} [RCLike K] {d : ℕ}

def project (a b : Fin d) (x : Vec K d) : Row := (embed (x a), embed (x b))

theorem projected {a b : Fin d} (hab : a ≠ b) {U : Square K d} (hu : Basis U) :
    Frame univ (fun i => project a b (U i)) := by
  have gram (i j : Fin d) : ∑ l, embed (U l i) * conj (embed (U l j)) =
      if i = j then 1 else 0 := by
    have h := congrArg (embed : K → ℂ) (hu.1 i j)
    simpa only [map_sum,map_mul,embed_conj,apply_ite embed,map_one,map_zero] using h
  have hn (j : Fin d) : ∑ i, ‖embed (U i j)‖^2 = 1 := by
    have h := gram j j
    rw [if_pos rfl] at h
    simp only [Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_sum] at h
    exact_mod_cast h
  exact ⟨hn a,hn b,by simpa [project,cross,hab] using gram a b⟩

theorem project_bound {a b : Fin d} (hab : a ≠ b) {x : Vec K d} (hx : UnitVec x) :
    p (project a b x) ≤ 1 := by
  simp only [project,p,embed_norm]
  calc
    _ = ∑ i ∈ ({a,b} : Finset (Fin d)), ‖x i‖ ^ 2 := by simp [hab]
    _ ≤ ∑ i, ‖x i‖ ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = 1 := hx

theorem antipodal {ι : Type*} [DecidableEq ι] {s : Finset ι} {r : ι → Row}
    (F : Frame s r) {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i)
    (hp : p (r i) = 1) (hq : 0 < p (r j)) : z (r j) = -z (r i) := by
  let G := fun l => p (r l) * (1 + dot (r l) (r i))
  have he : ∑ l ∈ s.erase i, G l = 0 := by
    have h := F.energy (r i)
    rw [← sum_erase_add _ _ hi,self_dot (show 0 < p (r i) by rw [hp]; norm_num),hp] at h
    unfold G
    linarith
  have hn (l : ι) : 0 ≤ 1 + dot (r l) (r i) := by
    linarith [pair_sq (r l) (r i), sq_nonneg ‖z (r l) + z (r i)‖]
  have hl := single_le_sum (f := G) (fun l _ => mul_nonneg (p_nonneg _) (hn l)) hj
  rw [he] at hl
  have hz : 1 + dot (r j) (r i) ≤ 0 := nonpos_of_mul_nonpos_right hl hq
  apply eq_neg_of_add_eq_zero_left
  apply norm_eq_zero.mp
  nlinarith [pair_sq (r j) (r i)]

theorem invariants (u : Row) (w : ℂ) (hw : ‖w‖ = 1) :
    p (w*u.1,w*u.2) = p u ∧ z (w*u.1,w*u.2) = z u ∧ ‖w*u.2‖ = ‖u.2‖ := by
  have hc : cross (w * u.1, w * u.2) = cross u := by
    have he : w * conj w = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hw]; simp
    simp only [cross,map_mul]
    calc
      _ = (w * conj w) * (u.1 * conj u.2) := by ring
      _ = _ := by rw [he,one_mul]
  simp only [z,Y,hc,X,p,norm_mul,hw,one_mul,and_self]

theorem mp : Measurable p := (show Continuous p by unfold p; fun_prop).measurable

theorem mz : Measurable z := by
  have hx : Continuous X := by unfold X; fun_prop
  have hy : Continuous Y := by
    have hc : Continuous (fun u : Row => conj u.2) := Complex.continuous_conj.comp continuous_snd
    exact continuous_const.mul (Complex.continuous_re.comp (continuous_fst.mul hc))
  have he : z = fun v => ((X v / p v : ℝ) : ℂ) + ((Y v / p v : ℝ) : ℂ) * Complex.I := by
    funext v; apply Complex.ext <;> simp [z]
  rw [he]
  exact (Complex.continuous_ofReal.measurable.comp (hx.measurable.div mp)).add
    ((Complex.continuous_ofReal.measurable.comp (hy.measurable.div mp)).mul_const _)

/-- A whole open hemisphere of pure directions can be used at once. -/
def peak (u : Row) := p u = 1 ∧ 0 < (z u).re
instance (u : Row) : Decidable (peak u) := by unfold peak; infer_instance

/-- The jump at the horizontal axis witnesses distance two. Away from a
peak only the second-coordinate energy is charged. -/
def test (u : Row) : ℝ :=
  if peak u then (if 0 ≤ (z u).im then 1 else -1) * (2 - ‖u.2‖^2)
  else if (z u).re < 0 then (if 0 < (z u).im then 1 else -1) * ‖u.2‖^2 else 0

theorem measurable_test : Measurable test := by
  have hr := Complex.continuous_re.measurable.comp mz
  have hi := Complex.continuous_im.measurable.comp mz
  have hn : Measurable (fun u : Row => ‖u.2‖^2) := measurable_snd.norm.pow_const _
  unfold test
  apply Measurable.ite ((measurableSet_eq_fun mp measurable_const).inter
    (measurableSet_lt measurable_const hr))
  · exact (Measurable.ite (measurableSet_le measurable_const hi) measurable_const
      measurable_const).mul (measurable_const.sub hn)
  · exact Measurable.ite (measurableSet_lt hr measurable_const)
      ((Measurable.ite (measurableSet_lt measurable_const hi) measurable_const
        measurable_const).mul hn) measurable_const

theorem small {u : Row} (h : ¬peak u) : |test u| ≤ ‖u.2‖^2 := by
  rw [test,if_neg h]
  split_ifs <;> simp [abs_of_nonneg (sq_nonneg ‖u.2‖),sq_nonneg]

theorem all_frames {ι : Type*} [DecidableEq ι] {s : Finset ι} {r : ι → Row}
    (F : Frame s r) : |∑ i ∈ s, test (r i)| ≤ 1 := by
  by_cases he : ∃ i ∈ s, peak (r i)
  · obtain ⟨i,hi,hp⟩ := he
    let a : ℝ := if 0 ≤ (z (r i)).im then 1 else -1
    have eq (j) (hj : j ∈ s.erase i) : test (r j) = -a * ‖(r j).2‖^2 := by
      rcases (p_nonneg (r j)).eq_or_lt with h|h
      · have hv : ‖(r j).2‖^2 = 0 := by
          unfold p at h; nlinarith [sq_nonneg ‖(r j).1‖]
        simp [test,peak,← h,hv]
      have hz := antipodal F hi hj hp.1 h
      simp only [test,peak,hz,Complex.neg_re,Complex.neg_im,neg_lt_zero.mpr hp.2,
        not_lt.mpr (neg_nonpos.mpr hp.2.le),and_false,if_false,if_true,a]
      split_ifs <;> first | ring1 | linarith
    have hm := F.second
    rw [← sum_erase_add _ _ hi] at hm
    rw [← sum_erase_add _ _ hi,sum_congr rfl eq,← mul_sum,test,if_pos hp]
    unfold a
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  push_neg at he
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi => small (he i hi))).trans F.second.le)


def ray (a b : Fin d) (x : Vec K d) := test (project a b x)

theorem bound {u : Row} (hu : p u ≤ 1) : |test u| ≤ 2 := by
  have h : ‖u.2‖^2 ≤ 1 := by unfold p at hu; nlinarith [sq_nonneg ‖u.1‖]
  by_cases hp : peak u
  · rw [test,if_pos hp]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> nlinarith
  exact (small hp).trans (by linarith)

theorem borel_ray (K : Type*) [RCLike K] {a b : Fin d} (hab : a ≠ b) :
    Finite.BorelRay (ray (K := K) a b) := by
  refine ⟨?_,⟨2,fun _ hx => bound (project_bound hab hx)⟩,?_⟩
  · letI := borel (Vec K d)
    have hc : Continuous (project (K := K) a b) := (embed_continuous.comp (continuous_apply a)).prodMk
      (embed_continuous.comp (continuous_apply b))
    have hm := hc.borel_measurable
    rw [← BorelSpace.measurable_eq (α := Row)] at hm
    exact measurable_test.comp hm
  intro x _ w hw
  obtain ⟨hp,hz,hn⟩ := invariants (project a b x) (embed w) ((embed_norm w).trans hw)
  simp only [project] at hp hz hn
  simp only [ray,test,peak,project,map_mul,hp,hz,hn]

/-- Continuity of every quadratic along the real circle forces the lower
bound from the two one-sided values. The zero matrix attains it. -/
theorem distance (K : Type*) [RCLike K] {a b : Fin d} (hab : a ≠ b) :
    IsLeast (Errors (ray (K := K) a b)) 2 := by
  constructor
  · refine ⟨fun _ _ => 0,by simp [Hermitian],fun x hx => ?_⟩
    simpa [Q,ray] using bound (project_bound hab hx)
  rintro R ⟨A,_,fit⟩
  let x := fun s : ℝ => Real.sqrt (1-s^2)
  let q := fun s : ℝ => RCLike.re (A a a) * (x s)^2 + RCLike.re (A b b) * s^2 +
      (RCLike.re (A a b) + RCLike.re (A b a)) * x s * s
  have cq : Continuous q := by unfold q x; fun_prop

  have cn : Continuous (fun s : ℝ => -(2 - s^2) + R) := by fun_prop
  have step (s : ℝ) (hs : -(1/2) < s) (ht : s < 1/2) :
      |(if 0 ≤ s then (1:ℝ) else -1) * (2 - s^2) - q s| ≤ R := by
    have hh : s^2 < 1/2 := by nlinarith
    have hx : 0 < x s := Real.sqrt_pos.2 (by linarith)
    have hq : x s ^ 2 = 1-s^2 := Real.sq_sqrt (by linarith)
    have hu : x s ^ 2 + s^2 = 1 := by linarith
    have hv := fit _ (plane_unit hab hu)
    rw [plane_quad hab] at hv
    have hy : 0 ≤ 2 * (x s * s) ↔ 0 ≤ s := by
      rw [← mul_assoc,mul_nonneg_iff_of_pos_left (by positivity : 0 < 2*x s)]
    have he : project a b (plane (K := K) a b (x s) s) = realRow (x s) s := by
      simp [project,plane,hab.symm,embed_real,realRow]
    rw [ray,he,test] at hv
    have hg : p (realRow (x s) s) = 1 := (real_mass _ _).trans hu
    simpa [peak,z,hg,X,Y,cross,realRow,show 0 < (x s)^2 - s^2 by linarith,hy,q,
      p,hu] using hv
  have hp := (abs_le.mp (step 0 (by norm_num) (by norm_num))).2
  norm_num at hp
  have hn : (0:ℝ) ∈ closure (Set.Ioo (-(1/2) : ℝ) 0) := by
    rw [closure_Ioo (by norm_num : (-(1/2) : ℝ) ≠ 0)]
    exact ⟨by norm_num,le_rfl⟩
  have hl : q 0 ≤ -(2 - (0:ℝ)^2) + R := by
    refine closure_minimal ?_ (isClosed_le cq cn) hn
    intro s h
    change q s ≤ -(2-s^2) + R
    have h' := (abs_le.mp (step s h.1 (by linarith [h.2]))).1
    rw [if_neg (not_le.mpr h.2)] at h'
    linarith
  linarith

/-- Two explicit split bases certify the lower oscillation bound. -/
theorem axis_radius (K : Type*) [RCLike K] {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (G : Row → ℝ)
    (hz : G (0,0) = 0)
    (h₁ : G e + G (vertical (1/2)) + G (vertical (1/2)) = 1)
    (h₂ : G (turn e) + G (horizontal (1/2)) + G (horizontal (1/2)) = -1) :
    ∀ R ∈ Radii (fun x : Vec K d => G (project a b x)), 1 ≤ R := by
  rintro R ⟨m,hm⟩
  have hp := (abs_le.mp (hm _ (rotate_basis K hbc))).2
  have hn := (abs_le.mp (hm _ (rotate_basis K hac))).1
  have hs (i : Fin d) :
      (embed (rotate (K := K) a c i a),embed (rotate (K := K) a c i b)) =
        splitRows b a c (turn e) (horizontal (1/2)) (horizontal (1/2)) i := by
    have hh := congrArg Prod.swap (project_rotate hab.symm hbc hac K i)
    simpa [splitRows,apply_ite Prod.swap,turn,e,a0,realRow,horizontal,vertical] using hh
  simp only [project,project_rotate hab hac hbc K,hs] at hp hn
  rw [split_sum G hz (mem_univ a) (by simp [hab.symm] : b ∈ univ.erase a)
    (by simp [hac.symm,hbc.symm] : c ∈ (univ.erase a).erase b)] at hp
  rw [split_sum G hz (mem_univ b) (by simp [hab] : a ∈ univ.erase b)
    (by simp [hbc.symm,hac.symm] : c ∈ (univ.erase b).erase a)] at hn
  linarith

theorem sharp (K : Type*) [RCLike K] {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsLeast (Radii (ray (K := K) a b)) 1 := by
  constructor
  · exact ⟨0,fun U hu => by simpa [ray] using all_frames (projected hab hu)⟩
  exact axis_radius K hab hac hbc test (by simp [test,peak,p,z,X])
    (by norm_num [test,peak,e,a0,vertical,realRow,p,z,X,Y,cross,Real.sq_sqrt])
    (by norm_num [test,peak,e,a0,turn,horizontal,realRow,p,z,X,Y,cross,Real.sq_sqrt])

theorem ratio_two (K : Type*) [RCLike K] (hd : 3 ≤ d) : 2 ∈ Finite.ratios K d := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  let c : Fin d := ⟨2,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  refine ⟨ray a b,borel_ray K hab,?_,?_⟩ <;> rw [(sharp K hab hac hbc).csInf_eq]
  · norm_num
  · rw [(distance K hab).csInf_eq,div_one]

theorem quotient_two (K : Type*) [RCLike K] (hd : 3 ≤ d) :
    ((2 : ℝ) : EReal) ≤ Extrema.quotient K d :=
  le_sSup ⟨_,ratio_two K hd,rfl⟩

/-- The four-point version uses only four marked directions and their
antipodes. It works at arbitrary positive spacing, not just near zero. -/
def mark (r : ℝ) : ℂ := ⟨(1-r^2)/(1+r^2),2*r/(1+r^2)⟩

theorem mark_injective : Function.Injective mark := by
  have inv (r : ℝ) : (mark r).im / (1+(mark r).re) = r := by
    have hn : 0 < 1+r^2 := by positivity
    have he : 1+(mark r).re = 2/(1+r^2) := by
      simp only [mark]
      field_simp
      ring
    rw [he]
    simp only [mark]
    field_simp
  intro r s he
  rw [← inv r,he,inv]

theorem mark_distinct {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    mark r ≠ -mark t := by
  intro he
  have hi := congrArg Complex.im he
  simp only [mark,Complex.neg_im] at hi
  have zr : r = 0 := by
    by_contra h
    have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    linarith [show 0 < 2*r/(1+r^2) by positivity,show 0 ≤ 2*t/(1+t^2) by positivity]
  have zt : t = 0 := by
    by_contra h
    have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm h)
    linarith [show 0 < 2*t/(1+t^2) by positivity,show 0 ≤ 2*r/(1+r^2) by positivity]
  have h := congrArg Complex.re he
  norm_num [mark,zr,zt] at h

def tag (s : ℝ) (y : ℂ) : ℝ :=
  if y = mark 0 ∨ y = mark (2*s) then 1
  else if y = mark s ∨ y = mark (3*s) then -1 else 0

theorem tag_values {s : ℝ} (hs : 0 < s) :
    tag s (mark 0) = 1 ∧ tag s (mark s) = -1 ∧
    tag s (mark (2*s)) = 1 ∧ tag s (mark (3*s)) = -1 := by
  simp [tag,mark_injective.eq_iff,show s ≠ 0 by linarith,show s ≠ 2*s by linarith,
    show 3*s ≠ 0 by linarith,show 3*s ≠ 2*s by linarith]

theorem tag_bound (s : ℝ) (y : ℂ) : |tag s y| ≤ 1 := by
  unfold tag; split_ifs <;> norm_num

theorem tag_support {s : ℝ} {y : ℂ} (hs : 0 < s) (h : tag s y ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 3*s ∧ y = mark r := by
  unfold tag at h
  split at h
  · rename_i he
    rcases he with he|he
    · exact ⟨0,le_rfl,by linarith,he⟩
    · exact ⟨2*s,by linarith,by linarith,he⟩
  split at h
  · rename_i he
    rcases he with he|he
    · exact ⟨s,hs.le,by linarith,he⟩
    · exact ⟨3*s,by linarith,le_rfl,he⟩
  contradiction

theorem tag_anti {s : ℝ} {y : ℂ} (hs : 0 < s) (h : tag s y ≠ 0) : tag s (-y) = 0 := by
  by_contra hn
  obtain ⟨r,hr,_,he⟩ := tag_support hs h
  obtain ⟨t,ht,_,hf⟩ := tag_support hs hn
  rw [he] at hf
  exact mark_distinct ht hr hf.symm

def four (s : ℝ) (u : Row) : ℝ :=
  if p u = 1 ∧ tag s (z u) ≠ 0 then 2*tag s (z u) else -p u * tag s (-z u)

theorem four_small {s : ℝ} (hs : 0 < s) (u : Row) (h : ¬(p u = 1 ∧ tag s (z u) ≠ 0)) :
    |four s u| ≤ (1+9*s^2)*‖u.2‖^2 := by
  rw [four,if_neg h,abs_mul,abs_neg,abs_of_nonneg (p_nonneg u)]
  by_cases ht : tag s (-z u) = 0
  · rw [ht,abs_zero,mul_zero]; positivity
  obtain ⟨r,hr,hb,he⟩ := tag_support hs ht
  apply (mul_le_of_le_one_right (p_nonneg u) (tag_bound _ _)).trans
  have hz := (coords u).1
  rw [show z u = -mark r by rw [← he,neg_neg],Complex.neg_re,mark] at hz
  dsimp only at hz
  have hh : 0 < 1+r^2 := by positivity
  field_simp at hz
  unfold p X at *
  nlinarith only [hz,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr hb 2) (sq_nonneg ‖u.2‖)]

theorem four_frames {ι : Type*} [DecidableEq ι] {b : Finset ι} {r : ι → Row}
    (F : Frame b r) {s : ℝ} (hs : 0 < s) :
    |∑ i ∈ b, four s (r i)| ≤ 1 + 9*s^2 := by
  by_cases he : ∃ i ∈ b, p (r i) = 1 ∧ tag s (z (r i)) ≠ 0
  · obtain ⟨i,hi,hp,ht⟩ := he
    have eq (j) (hj : j ∈ b.erase i) :
        four s (r j) = -p (r j) * tag s (z (r i)) := by
      rcases (p_nonneg (r j)).eq_or_lt with h|h
      · simp [four,← h]
      rw [four,antipodal F hi hj hp h,tag_anti hs ht,neg_neg,if_neg (by simp)]
    have hm := F.mass
    rw [← sum_erase_add _ _ hi,hp] at hm
    rw [← sum_erase_add _ _ hi,sum_congr rfl eq,← sum_mul,sum_neg_distrib,
      show ∑ j ∈ b.erase i, p (r j) = 1 by linarith,
      four,if_pos ⟨hp,ht⟩,show ∀ x : ℝ, -1*x+2*x=x by intro x; ring]
    nlinarith [tag_bound s (z (r i))]
  push_neg at he
  apply (abs_sum_le_sum_abs _ _).trans
  have hh := sum_le_sum (s := b) (fun i hi => four_small hs (r i)
    (fun h => h.2 (he i hi h.1)))
  rwa [← mul_sum,F.second,mul_one] at hh

def first (r : ℝ) := Real.sqrt (1/(1+r^2))

theorem first_sq (r : ℝ) : first r ^ 2 = 1/(1+r^2) := Real.sq_sqrt (by positivity)

theorem first_unit (r : ℝ) : first r ^ 2 + (r * first r)^2 = 1 := by
  rw [mul_pow,first_sq]
  have h : 0 < 1+r^2 := by positivity
  field_simp

theorem mark_real (r : ℝ) : z (realRow (first r) (r * first r)) = mark r := by
  rw [z,real_mass,first_unit]
  apply Complex.ext
  · simp [X,realRow,mark,mul_pow,first_sq]
    have h : 0 < 1+r^2 := by positivity
    field_simp
  simp [Y,cross,realRow,mark]
  rw [show 2*(first r*(r*first r)) = 2*r*first r^2 by ring,first_sq]
  ring

def point (a b : Fin d) (r : ℝ) : Vec K d := plane a b (first r) (r*first r)

theorem point_unit {a b : Fin d} (hab : a ≠ b) (r : ℝ) :
    UnitVec (point (K := K) a b r) := plane_unit hab (first_unit r)

def weighted (a b : Fin d) (g : Vec K d → ℝ) (r : ℝ) :=
  (1+r^2)*g (point a b r)

theorem weighted_quad {a b : Fin d} (hab : a ≠ b) (A : Square K d) (r : ℝ) :
    weighted a b (Q A) r = RCLike.re (A a a) + RCLike.re (A b b) * r^2 +
      (RCLike.re (A a b) + RCLike.re (A b a))*r := by
  rw [weighted,point,plane_quad hab,mul_pow]
  have aux (c : ℝ) : c*first r*(r*first r) = c*r*first r^2 := by ring
  rw [aux,first_sq]
  have h : 0 < 1+r^2 := by positivity
  field_simp

/-- The third finite difference kills every quadratic form. -/
theorem four_moment {a b : Fin d} (hab : a ≠ b) (A : Square K d) (s : ℝ) :
    weighted a b (Q A) 0 - 3*weighted a b (Q A) s +
    3*weighted a b (Q A) (2*s) - weighted a b (Q A) (3*s) = 0 := by
  simp only [weighted_quad hab]
  ring

def fourRay (a b : Fin d) (s : ℝ) (x : Vec K d) := four s (project a b x)

theorem four_point {a b : Fin d} (hab : a ≠ b) (r s : ℝ) (ht : tag s (mark r) ≠ 0) :
    fourRay a b s (point (K := K) a b r) = 2*tag s (mark r) := by
  have he : project a b (point (K := K) a b r) = realRow (first r) (r*first r) := by
    simp [project,point,plane,hab.symm,realRow,embed_real]
  rw [fourRay,he,four,mark_real,real_mass,first_unit,if_pos ⟨rfl,ht⟩]

theorem four_bound {u : Row} (hu : p u ≤ 1) (s : ℝ) : |four s u| ≤ 2 := by
  unfold four
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [tag_bound s (z u)]
  rw [abs_mul,abs_neg,abs_of_nonneg (p_nonneg _)]
  exact (mul_le_of_le_one_right (p_nonneg u) (tag_bound _ _)).trans (by linarith)

theorem four_distance (K : Type*) [RCLike K] {a b : Fin d} (hab : a ≠ b)
    {s : ℝ} (hs : 0 < s) : IsLeast (Errors (fourRay (K := K) a b s)) 2 := by
  constructor
  · refine ⟨fun _ _ => 0,by simp [Hermitian],fun x hx => ?_⟩
    simpa [Q,fourRay] using four_bound (project_bound hab hx) s
  rintro R ⟨A,_,fit⟩
  by_contra! hr
  have aux (r : ℝ) (ht : tag s (mark r) = 1 ∨ tag s (mark r) = -1) :
      0 < tag s (mark r)*weighted a b (Q A) r := by
    have hh := fit _ (point_unit hab r)
    rw [four_point hab r s (by rcases ht with h|h <;> linarith)] at hh
    rw [weighted,← mul_assoc,mul_comm (tag s (mark r)),mul_assoc]
    apply mul_pos (by positivity)
    obtain ⟨hl,hu⟩ := abs_le.mp hh
    rcases ht with h|h <;> rw [h] at hl hu ⊢ <;> linarith
  obtain ⟨h₀,h₁,h₂,h₃⟩ := tag_values hs
  have e₀ := aux 0 (Or.inl h₀)
  have e₁ := aux s (Or.inr h₁)
  have e₂ := aux (2*s) (Or.inl h₂)
  have e₃ := aux (3*s) (Or.inr h₃)
  rw [h₀] at e₀
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃] at e₃
  linarith only [e₀,e₁,e₂,e₃,four_moment hab A s]

theorem measurable_tag (s : ℝ) : Measurable (tag s) := by
  unfold tag
  apply Measurable.ite ((measurableSet_eq_fun measurable_id measurable_const).union
    (measurableSet_eq_fun measurable_id measurable_const)) measurable_const
  exact Measurable.ite ((measurableSet_eq_fun measurable_id measurable_const).union
    (measurableSet_eq_fun measurable_id measurable_const)) measurable_const measurable_const

theorem four_borel (K : Type*) [RCLike K] {a b : Fin d} (hab : a ≠ b) (s : ℝ) :
    Finite.BorelRay (fourRay (K := K) a b s) := by
  refine ⟨?_,⟨2,fun _ hx => four_bound (project_bound hab hx) s⟩,?_⟩
  · letI := borel (Vec K d)
    have hc : Continuous (project (K := K) a b) := (embed_continuous.comp (continuous_apply a)).prodMk
      (embed_continuous.comp (continuous_apply b))
    have hm := hc.borel_measurable
    rw [← BorelSpace.measurable_eq (α := Row)] at hm
    have ht := (measurable_tag s).comp mz
    have hf : Measurable (four s) := by
      unfold four
      apply Measurable.ite ((measurableSet_eq_fun mp measurable_const).inter
        (measurableSet_eq_fun ht measurable_const).compl)
      · exact measurable_const.mul ht
      exact mp.neg.mul ((measurable_tag s).comp mz.neg)
    exact hf.comp hm
  intro x _ w hw
  obtain ⟨hp,hz,_⟩ := invariants (project a b x) (embed w) ((embed_norm w).trans hw)
  simp only [project] at hp hz
  simp only [fourRay,four,project,map_mul,hp,hz]

theorem four_radius (K : Type*) [RCLike K] {a b : Fin d} (hab : a ≠ b)
    {s : ℝ} (hs : 0 < s) : 1+9*s^2 ∈ Radii (fourRay (K := K) a b s) := by
  exact ⟨0,fun U hu => by simpa [fourRay] using four_frames (projected hab hu) hs⟩

theorem four_radius_lower (K : Type*) [RCLike K] {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {s : ℝ} (hs : 0 < s) :
    ∀ R ∈ Radii (fourRay (K := K) a b s), 1 ≤ R := by
  have ht := (tag_values hs).1
  have hn := tag_anti hs (show tag s (mark 0) ≠ 0 by rw [ht]; norm_num)
  have h₁ : z e = mark 0 := by
    apply Complex.ext <;> norm_num [z,e,a0,realRow,mark,p,X,Y,cross]
  have h₂ : z (turn e) = -mark 0 := by
    apply Complex.ext <;> norm_num [z,e,a0,turn,realRow,mark,p,X,Y,cross]
  have h₃ : z (horizontal (1/2)) = mark 0 := by
    apply Complex.ext <;> norm_num [z,horizontal,realRow,mark,p,X,Y,cross,Real.sq_sqrt]
  have h₄ : z (vertical (1/2)) = -mark 0 := by
    apply Complex.ext <;> norm_num [z,vertical,realRow,mark,p,X,Y,cross,Real.sq_sqrt]
  refine axis_radius K hab hac hbc (four s) (by simp [four,p]) ?_ ?_
  · simp only [four,h₁,h₄,hn,ht,neg_neg]
    norm_num [e,a0,vertical,realRow,p,Real.sq_sqrt]
  simp only [four,h₂,h₃,hn,ht,neg_neg]
  norm_num [turn,e,a0,horizontal,realRow,p,Real.sq_sqrt]

theorem four_ratio (K : Type*) [RCLike K] (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    ∃ C ∈ Finite.ratios K d, 2/(1+9*s^2) ≤ C ∧ C ≤ 2 := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  let c : Fin d := ⟨2,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  let g := fourRay (K := K) a b s
  have h₁ : 1+9*s^2 ∈ Radii g := four_radius K hab hs
  have h₂ := four_radius_lower K hab hac hbc hs
  have hl : 1 ≤ sInf (Radii g) := le_csInf ⟨_,h₁⟩ (fun _ h => h₂ _ h)
  have hu : sInf (Radii g) ≤ 1+9*s^2 := csInf_le ⟨1,fun _ h => h₂ _ h⟩ h₁
  have hp : 0 < sInf (Radii g) := by linarith
  refine ⟨2/sInf (Radii g),⟨g,four_borel K hab s,hp,?_⟩,
    div_le_div_of_nonneg_left (by norm_num) hp hu,?_⟩
  · rw [show sInf (Errors g) = 2 from (four_distance K hab hs).csInf_eq]
  · exact (div_le_iff₀ hp).mpr (by linarith)

end ProjectiveMomentLifting.Slopes
