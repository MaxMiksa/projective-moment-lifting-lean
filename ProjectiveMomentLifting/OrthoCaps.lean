import ProjectiveMomentLifting.OrthoLaw

/-! Two exact regroupings. The small-mass bound uses the ambient fit
on a signed measure of mass at most twice the distinguished mass.
The other bound estimates the complement with one column removed. -/
noncomputable section
namespace ProjectiveMomentLifting.OrthoLaw
variable {D a q U V R B E W S T X L W' S' T' X' : ℝ}

theorem mass (hd : 0 < D) (hq : q = a^2 + (1-a^2)/D) :
    D*q = D*a^2 + (1-a^2) := by rw [hq,mul_add,mul_div_cancel₀ _ hd.ne']

theorem caps (hd : 1 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hq : q = a^2 + (1-a^2)/D) :
    0 ≤ 1-a^2 ∧ 0 ≤ q ∧ 0 ≤ 1-q ∧ 1-a^2 ≤ D*q := by
  have h : 0 < D := by linarith
  have hr : 0 ≤ 1-a^2 := by nlinarith
  have h₁ := mass h hq
  refine ⟨hr,by rw [hq];positivity,?_,by nlinarith [mul_nonneg h.le (sq_nonneg a)]⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) hr]

theorem scale {r x c : ℝ} (h : |x| ≤ c) (hr : 0 ≤ r) :
    -(r*c) ≤ r*x ∧ r*x ≤ r*c := by
  rw [← abs_le,abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h hr

set_option maxHeartbeats 800000 in
theorem small (hd : 1 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hq : q = a^2 + (1-a^2)/D) (hu : 0 ≤ U) (hr : 0 ≤ R)
    (hb : |B| ≤ R) (he : |E| ≤ R)
    (hw : |W-W'| ≤ D*(U*R)) (hs : |S-S'| ≤ U*R)
    (hl : |E-L| ≤ D*(U*R))
    (ht : |T-T'| ≤ D*(U*R)) (hx : |X-X'| ≤ D*(U*R))
    (hm : q*W' = a^2*L + (1-a^2)*S') (hp : W'+X'=L+T') :
    |q*W+(1-a^2)*(B-S)-E| ≤ D*((2*U+2)*q*R) ∧
    |q*(T-X)+(1-a^2)*(B-S)-(1-q)*E| ≤ D*((4*U+2)*q*R) := by
  obtain ⟨hn,hq',_,hD⟩ := caps hd ha ha' hq
  have hd' : 0 < D := by linarith
  have m := mass hd' hq
  have m' := congrArg (· * (U*R)) m
  dsimp at m'
  have l := mul_le_mul_of_nonneg_right hD hr
  have l' := mul_le_mul_of_nonneg_right hD (mul_nonneg hu hr)
  have hb' := scale hb hn
  have he' := scale he hn
  have hs' := scale hs hn
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hb',he',hs',scale hw hq',scale hl (sq_nonneg a),hm,m',l]
  · have he'' := scale hl (show 0 ≤ q-a^2 by rw [hq]; linarith [div_nonneg hn hd'.le])
    have hr' := congrArg (q * ·) hp
    dsimp at hr'
    rw [abs_le]
    constructor <;> linarith only [hb',he',hs',he'',scale ht hq',scale hx hq',hm,hr',m',l,l']

set_option maxHeartbeats 800000 in
theorem large (hd : 1 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hq : q = a^2 + (1-a^2)/D)
    (hB : |B-L-(S-S')| ≤ (D-1)*(U*R))
    (hl : |E-L| ≤ D*(U*R))
    (ht : |T-T'| ≤ D*(U*R)) (hx : |X-X'| ≤ D*(U*R))
    (hm : q*W' = a^2*L + (1-a^2)*S') (hp : W'+X'=L+T') :
    |q*(T-X)+(1-a^2)*(B-S)-(1-q)*E| ≤ D*(2*U*R) := by
  obtain ⟨hn,hq',hn',_⟩ := caps hd ha ha' hq
  have hr' := congrArg (q * ·) hp
  have m' := congrArg (· * (U*R)) (mass (by linarith : 0 < D) hq)
  dsimp at m' hr'
  rw [abs_le]
  constructor <;> linarith only [scale hB hn,scale hl hn',scale ht hq',scale hx hq',hm,hr',m']

theorem trace_cap (hd : 1 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hq : q = a^2 + (1-a^2)/D)
    (hB : |B-L-(S-S')| ≤ (D-1)*(V*R))
    (hl : |L| ≤ R) (he : |E| ≤ R) (hw : |W-W'| ≤ D*(V*R))
    (hm : q*W' = a^2*L + (1-a^2)*S') :
    |q*W+(1-a^2)*(B-S)-E| ≤ D*((V+2/D)*R) := by
  obtain ⟨hn,hq',_,_⟩ := caps hd ha ha' hq
  have hd' : 0 < D := by linarith
  have m' := congrArg (· * (V*R)) (mass hd' hq)
  dsimp at m'
  rw [← mul_assoc D, mul_add D,mul_div_cancel₀ _ hd'.ne',abs_le]
  constructor <;> linarith only [scale hB hn,scale hw hq',abs_le.mp hl,abs_le.mp he,hm,m']

end ProjectiveMomentLifting.OrthoLaw
