import ProjectiveMomentLifting.LocalFitSize
import ProjectiveMomentLifting.SharpDensity
import ProjectiveMomentLifting.Repeated

noncomputable section
namespace ProjectiveMomentLifting.LocalFit
open MeasureTheory SharpDensity Positive Density Rates Module Real
open scoped InnerProductSpace Classical
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [FiniteDimensional 𝕜 E]

theorem endpoint {k : ℕ} {x y : Fin k → E} (hx : Orthonormal 𝕜 x) (hy : Orthonormal 𝕜 y)
    (he : ∀ i, y i ∈ Submodule.span 𝕜 (Set.range x))
    {c r : ℝ} {f : E → ℝ} (hf : Positive.Frames 𝕜 (Fin (Module.finrank 𝕜 E)) f c r) :
    |(∑ i, f (x i)) - (∑ i, f (y i))| ≤ 2*r := by
  let S := Submodule.span 𝕜 (Set.range x)
  have hk : finrank 𝕜 S = k := by
    simpa using finrank_span_eq_card hx.linearIndependent
  let b := stdOrthonormalBasis 𝕜 Sᗮ
  have hc : Fintype.card (Fin k ⊕ Fin (finrank 𝕜 Sᗮ)) = finrank 𝕜 E := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,← hk,S.finrank_add_finrank_orthogonal]
  have h (w : Fin k → E) (hw : Orthonormal 𝕜 w) (hm : ∀ i, w i ∈ S) :
      |(∑ i, f (w i)) + (∑ j, f (b j)) - c| ≤ r := by
    let z := fun i => (⟨w i,hm i⟩ : S)
    have hz : Orthonormal 𝕜 z := ⟨hw.1,fun _ _ hij => hw.2 hij⟩
    let e := (Fintype.equivFinOfCardEq hc).symm
    have hh := hf _ ((Restriction.join_orthonormal hz b.orthonormal).comp e e.injective)
    change |(∑ i, f (Restriction.join z b (e i))) - c| ≤ r at hh
    rw [e.sum_comp (fun j => f (Restriction.join z b j)), Fintype.sum_sum_type] at hh
    exact hh
  obtain ⟨a,a'⟩ := abs_le.mp (h x hx (fun i => Submodule.subset_span (Set.mem_range_self i)))
  obtain ⟨b,b'⟩ := abs_le.mp (h y hy he)
  rw [abs_le]
  constructor <;> linarith

lemma simplex [Fintype ι] (S : Submodule 𝕜 E) {k : ℕ} (hk : finrank 𝕜 S = k)
    {H : ℝ → ℝ} {c r : ℝ}
    (h : Frames 𝕜 (Fin (finrank 𝕜 E)) (fun y => H (‖S.orthogonalProjection y‖^2)) c r)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1)
    (hd : Fintype.card ι * k ≤ finrank 𝕜 E) :
    |k * (∑ i, H (t i)) + ((finrank 𝕜 E:ℝ) - Fintype.card ι * k) * H 0 - c| ≤ r := by
  let u := stdOrthonormalBasis 𝕜 S
  let w := fun a : ι × Fin (finrank 𝕜 S) => piece 𝕜 (u a.2) (t a.1)
  have hw : ParsevalList 𝕜 w := by
    intro y
    rw [Fintype.sum_prod_type]
    simp only [w,piece_sq _ _ (ht _), ← Finset.mul_sum,u.sum_sq_norm_inner,← Finset.sum_mul,hs,one_mul]
  have hsize : Fintype.card (ι × Fin (finrank 𝕜 S)) ≤ finrank 𝕜 E := by simpa [hk] using hd
  have hf := padded S (fun x => H (‖x‖^2)) h w hw hsize
  have he (i : ι) (j : Fin (finrank 𝕜 S)) : ‖w (i,j)‖^2 = t i := by
    simp [w,piece,norm_smul,RCLike.norm_ofReal,u.norm_eq_one,sq_abs,sq_sqrt (ht i)]
  rw [Fintype.sum_prod_type] at hf
  simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
    norm_zero,zero_pow (by decide : 2 ≠ 0),Fintype.card_prod,hk,Nat.cast_mul] using hf

private lemma bounded_test {g : ℝ → ℝ} {A r C : ℝ} {m : ℕ} (hm : 3 ≤ m) (hr : 0 < r)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |g t| ≤ C)
    (axis : |A| ≤ r)
    (many : ∀ j : ℕ, j < m → ∀ t : ℝ, 0 ≤ t → j*t ≤ 1 →
      |A + j*g t + g (1-j*t)| ≤ r)
    (triple : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t+s ≤ 1 →
      |A + g t + g s + g (1-t-s)| ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |g t| ≤ max (6/((m:ℝ)-1)) (12*t) * r := by
  have pair (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) : |A + g s + g (1-s)| ≤ r := by
    simpa using many 1 (by omega) s h.1 (by simpa using h.2)
  let s := (fun x => |g x|) '' Set.Icc (0:ℝ) 1
  let M := sSup s
  have hbound : BddAbove s := by
    refine ⟨C,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hb x hx
  have hM (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : |g x| ≤ M :=
    le_csSup hbound ⟨x,hx,rfl⟩
  have hstep : M ≤ (M + 4*r)/2 := by
    apply csSup_le (show s.Nonempty from ⟨_,t,ht,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    rw [abs_le]
    by_cases h : x+x ≤ 1
    · have ha := abs_le.mp (triple x x hx.1 hx.1 h)
      have hp := abs_le.mp (pair (x+x) ⟨add_nonneg hx.1 hx.1,h⟩)
      rw [← sub_sub] at hp
      have hm' := abs_le.mp (hM (x+x) ⟨add_nonneg hx.1 hx.1,h⟩)
      constructor <;> linarith
    · have ha := abs_le.mp (triple (1-x) (1-x) (by linarith [hx.2])
        (by linarith [hx.2]) (by linarith))
      have hp := abs_le.mp (pair x hx)
      have hm' := abs_le.mp (hM (1-(1-x)-(1-x)) ⟨by linarith,by linarith [hx.2]⟩)
      have hz := abs_le.mp axis
      constructor <;> linarith
  have hbasic (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : |g x| ≤ 4*r :=
    (hM x hx).trans (by linarith)
  have rep (j : ℕ) (hj : j < m) (hu : j*t ≤ 1) :
      (j:ℝ) * |g t| ≤ 6*r := by
    have h := abs_le.mp (many j hj t ht.1 hu)
    have ha := abs_le.mp axis
    have hb' := abs_le.mp (hbasic (1-j*t)
      ⟨by linarith,sub_le_self _ (mul_nonneg (Nat.cast_nonneg j) ht.1)⟩)
    rw [← abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j),← abs_mul,abs_le]
    constructor <;> linarith
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  by_cases cap : ((m:ℝ)-1)*t ≤ 1
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
    have he : ((m-1:ℕ):ℝ) = m-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have h := rep (m-1) (by omega) (by rwa [he])
    rw [he] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith),mul_comm]
    exact h
  have hp : 0 < t := by
    by_contra! h
    exact cap ((mul_nonpos_of_nonneg_of_nonpos (by linarith) h).trans zero_le_one)
  let j := ⌊1/t⌋₊
  have hj : (j:ℝ)*t ≤ 1 := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hj' : 1 < ((j:ℝ)+1)*t := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hlo : 1 ≤ j := Nat.le_floor (by rw [le_div_iff₀ hp]; simpa using ht.2)
  have hlt : (j:ℝ) < (m:ℝ)-1 := lt_of_mul_lt_mul_right (hj.trans_lt (not_le.mp cap)) ht.1
  have hjm : j < m := by exact_mod_cast (show (j:ℝ) < m by linarith)
  have hlo' : (1:ℝ) ≤ j := by exact_mod_cast hlo
  have hc : 6 ≤ (j:ℝ)*(12*t) := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by linarith)
  rw [← mul_assoc]
  exact (rep j hjm hj).trans (mul_le_mul_of_nonneg_right hc hr.le)

theorem envelope {N k : ℕ} (S : Submodule 𝕜 E) (hk : Module.finrank 𝕜 S = k)
    (hk0 : 0 < k) (hn : Rates.admissible (Module.finrank 𝕜 E) N) (hle : k ≤ Rates.rankCap N)
    {H : ℝ → ℝ} {c : ℝ} {r : ℝ} (hr : 0 < r)
    (h : Positive.Frames 𝕜 (Fin (Module.finrank 𝕜 E)) (fun y => H (‖S.orthogonalProjection y‖^2)) c r)
    {C : ℝ} (hi : ∀ t : ℝ, |H t| ≤ C) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |H t - (H 0 + (H 1-H 0)*t)| ≤ 24*(1/(Module.finrank 𝕜 E : ℝ)+t/k)*r := by
  let d := finrank 𝕜 E
  let m := d / k
  have hd : 3*k ≤ d := by
    obtain ⟨n,hn,hs,-⟩ := size hn hle
    change _ ≤ d at hs
    nlinarith
  have hm : 3 ≤ m := (Nat.le_div_iff_mul_le hk0).mpr hd
  let A := k * H 1 + ((d:ℝ)-k) * H 0 - c
  let g := fun t => (k:ℝ) * Repeated.residual H t
  have many (j : ℕ) (hj : j < m) (t : ℝ) (ht : 0 ≤ t) (hu : j*t ≤ 1) :
      |A + j*g t + g (1-j*t)| ≤ r := by
    let p := fun a : Option (Fin j) => Option.elim a (1-j*t) (fun _ => t)
    have hp : ∀ i, 0 ≤ p i := by
      rintro (_|i)
      · exact sub_nonneg.mpr hu
      · exact ht
    have hs : ∑ i, p i = 1 := by simp [Fintype.sum_option,p]
    have hc : Fintype.card (Option (Fin j)) * k ≤ finrank 𝕜 E := by
      rw [Fintype.card_option,Fintype.card_fin]
      exact (Nat.le_div_iff_mul_le hk0).mp hj
    have ha := simplex S hk h p hp hs hc
    simp only [p,Fintype.sum_option,Option.elim,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Fintype.card_option,Nat.cast_add,Nat.cast_one] at ha
    convert ha using 2
    unfold A g Repeated.residual d
    ring
  have hb' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : |g t| ≤ k*(3*C) := by
    unfold g Repeated.residual
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    apply (abs_sub _ _).trans
    have h1 := abs_sub (H t) (t*H 1)
    rw [abs_mul,abs_of_nonneg ht.1] at h1
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    nlinarith [hi t,hi 1,hi 0,ht.1,ht.2, abs_nonneg (H 1), abs_nonneg (H 0)]
  have axis : |A| ≤ r := by simpa [g,Repeated.residual] using many 0 (by omega) 0 le_rfl (by simp)
  have triple : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t+s ≤ 1 →
      |A + g t + g s + g (1-t-s)| ≤ r := by
      intro t s ht hs hu
      let p : Fin 3 → ℝ := ![t,s,1-t-s]
      have hp (i) : 0 ≤ p i := by
        fin_cases i
        · exact ht
        · exact hs
        · exact show 0 ≤ 1-t-s by linarith
      have hsum : ∑ i, p i = 1 := by simp [p,Fin.sum_univ_succ]
      have ha := simplex S hk h p hp hsum (by simpa using hd)
      simp [p,Fin.sum_univ_succ] at ha
      convert ha using 2
      unfold A g Repeated.residual d
      ring
  intro t ht ht'
  have hb := bounded_test hm hr hb' axis many triple (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht,ht'⟩)
  unfold g Repeated.residual at hb
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k)] at hb
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hcap : (d:ℝ) ≤ ((m:ℝ)+1)*k := by
    exact_mod_cast (Nat.lt_mul_div_succ d hk0).le.trans_eq (Nat.mul_comm _ _)
  have hdp : 0 < d := by omega
  have hkr : (0:ℝ) < k := by positivity
  have hmpos : (0:ℝ) < m-1 := by linarith
  have hc : 6/((m:ℝ)-1) ≤ k*(24*(1/(d:ℝ))) := by
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ hmpos (by positivity)]
    nlinarith
  have ht'' : 0 ≤ t/k := by positivity
  change _ ≤ 24*(1/(d:ℝ)+t/k)*r
  rw [show H t - (H 0 + (H 1-H 0)*t) = H t - t*H 1 - (1-t)*H 0 by ring]
  apply le_of_mul_le_mul_left _ hkr
  rw [← mul_assoc]
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ hr.le
  rw [mul_add,mul_add,mul_left_comm (k:ℝ) 24 (t/k),mul_div_cancel₀ _ hkr.ne']
  exact max_le (hc.trans (le_add_of_nonneg_right (by positivity)))
    (by linarith [show 0 ≤ (k:ℝ)*(24*(1/(d:ℝ))) by positivity])

end ProjectiveMomentLifting.LocalFit
