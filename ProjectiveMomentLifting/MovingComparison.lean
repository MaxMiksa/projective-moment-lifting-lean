import ProjectiveMomentLifting.Selection

/-! An averaged two-point norm comparison with a bounded overlap error. -/
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
namespace ProjectiveMomentLifting.Moving
open Borel
variable {Y : Type*} [MeasurableSpace Y]

private abbrev TestDual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def clip (t : ℝ) := max (-1) (min 1 t)
theorem clip_bound (t : ℝ) : |clip t| ≤ 1 := by
  unfold clip
  rw [abs_le]
  constructor
  exacts [le_max_left _ _,max_le (by norm_num) (min_le_left _ _)]

theorem clip_neg (t : ℝ) : clip (-t) = -clip t := by
  unfold clip
  rcases le_total t (-1) with ht|ht
  · rw [min_eq_right (by linarith : t ≤ 1),max_eq_left ht,min_eq_left (by linarith),
      max_eq_right (by norm_num)]
    norm_num
  rcases le_total t 1 with ht'|ht'
  · rw [min_eq_right ht', max_eq_right ht,min_eq_right (by linarith),max_eq_right (by linarith)]
  · rw [min_eq_left ht',max_eq_right (by norm_num : (-1:ℝ) ≤ 1),min_eq_right (by linarith),
      max_eq_left (by linarith)]

theorem clip_err {t : ℝ} (ht : |t| ≤ 1) (a : ℝ) : |clip (t-a)-t| ≤ |a| := by
  unfold clip
  have := abs_le.mp ht
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    exact le_max_of_le_right (le_min (by linarith [abs_nonneg a]) (by linarith [le_abs_self a]))
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [abs_nonneg a]) (min_le_of_right_le (by linarith [neg_le_abs a]))

def cut (f g : F Y) : F Y :=
  pack (fun y => clip (value f y - value g y))
    (measurable_const.max (measurable_const.min ((measurable_value f).sub (measurable_value g))))
    1 (fun y => (Real.norm_eq_abs _).trans_le (clip_bound _))

theorem cut_swap (f g : F Y) : cut f g = -cut g f := by
  apply Borel.ext
  intro y
  change clip (value f y-value g y) = -clip (value g y-value f y)
  rw [← clip_neg,neg_sub]

private theorem diff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : TestDual V) (x y : V) : J (x-y) = J x - J y := map_sub J x y

private theorem opposite {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : TestDual V) (x : V) : J (-x) = -J x := map_neg J x

theorem one_side {n : ℕ} (g : Fin n → F Y) (hg : ∀ i y, |value (g i) y| ≤ 1)
    {C M : ℝ} (hc : 0 ≤ C) (hs : ∀ y, ∑ i, |value (g i) y| ≤ C)
    (J : TestDual (F Y)) (hj : ‖J‖ ≤ M) (i : Fin n) :
    (n:ℝ)*J (g i) - M*C ≤ ∑ j, J (cut (g i) (g j)) := by
  have he : ‖∑ j, (cut (g i) (g j)-g i)‖ ≤ C := by
    apply uniform_bound _ hc
    intro y
    change ‖(tests Y).eval y _‖ ≤ _
    rw [map_sum,Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ =>
      clip_err (hg i y) (value (g j) y))).trans (hs y))
  have h := (J.le_opNorm _).trans (mul_le_mul hj he (norm_nonneg _) ((norm_nonneg _).trans hj))
  rw [Real.norm_eq_abs,map_sum] at h
  simp only [diff,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  linarith [(abs_le.mp h).1]

theorem compare {n : ℕ} (hn : 0 < n) (g : Fin n → F Y)
    (hg : ∀ i y, |value (g i) y| ≤ 1)
    {C M W : ℝ} (hc : 0 ≤ C) (hs : ∀ y, ∑ i, |value (g i) y| ≤ C)
    (J : Fin n → TestDual (F Y)) (hj : ∀ i, ‖J i‖ ≤ M)
    (hpair : ∀ i j, ‖J i-J j‖ ≤ 2*W) :
    (∑ i, J i (g i)) ≤ n*W + M*C := by
  let z (i j : Fin n) := J i (cut (g i) (g j))
  have hm (i j : Fin n) : z i j + z j i ≤ 2*W := by
    have ht : ‖cut (g i) (g j)‖ ≤ 1 :=
      uniform_bound _ zero_le_one (fun y => (Real.norm_eq_abs _).trans_le (clip_bound _))
    have h := ((J i-J j).le_opNorm _).trans (mul_le_mul (hpair i j) ht
      (norm_nonneg _) ((norm_nonneg _).trans (hpair i j)))
    rw [mul_one,Real.norm_eq_abs,ContinuousLinearMap.sub_apply] at h
    unfold z
    rw [cut_swap (g j) (g i),opposite (J j),← sub_eq_add_neg]
    exact (le_abs_self _).trans h
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    one_side g hg hc hs (J i) (hj i) i
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hm i j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h₁ h₂
  rw [Finset.sum_comm (f := fun i j => z j i)] at h₂
  unfold z at h₂
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : 0 < (n:ℝ))
  linarith

end ProjectiveMomentLifting.Moving
