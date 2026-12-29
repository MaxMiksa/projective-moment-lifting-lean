import ProjectiveMomentLifting.SpectralAction

noncomputable section
open Real MeasureTheory
namespace ProjectiveMomentLifting.JointBound
open Haar RealIntegral
set_option maxHeartbeats 1200000

abbrev Func := C(Space,ℝ)
abbrev Form := Func →ₗ[ℝ] Func →ₗ[ℝ] ℝ

def pairing (a b : Space) : Form where
  toFun f :=
    { toFun := fun g => pair a b f g
      map_add' := by
        intro g h
        simp only [pair,ContinuousMap.add_apply,mul_add]
        exact integral_add (compactInt ((f.continuous.comp (eval_cont a)).mul
          (g.continuous.comp (eval_cont b)))) (compactInt ((f.continuous.comp (eval_cont a)).mul
          (h.continuous.comp (eval_cont b))))
      map_smul' := by
        intro c g
        simp [pair,mul_left_comm (f _ ) c,integral_const_mul] }
  map_add' := by
    intro f g
    ext h
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,pair,ContinuousMap.add_apply,add_mul]
    exact integral_add (compactInt ((f.continuous.comp (eval_cont a)).mul
      (h.continuous.comp (eval_cont b)))) (compactInt ((g.continuous.comp (eval_cont a)).mul
      (h.continuous.comp (eval_cont b))))
  map_smul' := by
    intro c f
    ext g
    simp [pair,mul_assoc,integral_const_mul]

def Eigenspace (P Q : Form) (f : Func) (n : ℕ) : Submodule ℝ Func where
  carrier := {g | (∀ h, Q h g = legendre n * P h g) ∧ (n = 1 → P f g = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨fun h => by rw [map_add,map_add,hu,hv,mul_add],fun e => by rw [map_add,hu' e,hv' e,zero_add]⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨fun h => by rw [map_smul,map_smul,hu]; simp; ring,fun e => by rw [map_smul,hu' e,smul_zero]⟩

def tower (P Q : Form) (f : Func) : ℕ → Submodule ℝ Func
  | 0 => ⊥
  | n+1 => tower P Q f n ⊔ Eigenspace P Q f n

theorem towerMono (P Q : Form) (f : Func) : Monotone (tower P Q f) :=
  monotone_nat_of_le_succ (fun n => by rw [tower]; exact le_sup_left)

theorem distinctLegendre {m n : ℕ} (h : m < n) : legendre m ≠ legendre n := by
  have pos (k : ℕ) : 0 < |legendre k| := by
    apply abs_pos.mpr
    unfold legendre
    have := Nat.centralBinom_pos k
    exact div_ne_zero (mul_ne_zero (by simp) (by positivity)) (by positivity)
  have anti : StrictAnti (fun k => |legendre k|) := by
    apply strictAnti_nat_of_succ_lt
    intro k
    rw [legendre_step,abs_div,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < (2:ℝ)*k+1),
      abs_of_pos (by positivity : 0 < (2:ℝ)*k+2),div_lt_iff₀ (by positivity)]
    linarith [pos k]
  exact fun e => (anti h).ne (congrArg abs e.symm)

variable {P Q : Form} {f u v : Func} {n m : ℕ}

theorem resolveTower (hu : u ∈ tower P Q f m) (hm : m ≤ n) :
    ∃ w ∈ tower P Q f m, ∀ h, Q h w - legendre n * P h w = P h u := by
  induction m generalizing u with
  | zero =>
    rw [tower,Submodule.mem_bot] at hu
    subst u
    exact ⟨0,Submodule.zero_mem _,by simp⟩
  | succ k ih =>
    rw [tower] at hu ⊢
    obtain ⟨l,hl,r,hr,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨w,hw,ew⟩ := ih hl (by omega)
    have e : legendre k - legendre n ≠ 0 := sub_ne_zero.mpr (distinctLegendre hm)
    refine ⟨w + (legendre k - legendre n)⁻¹ • r,Submodule.mem_sup.mpr
      ⟨w,hw,_,Submodule.smul_mem _ _ hr,rfl⟩,fun h => ?_⟩
    simp only [map_add,map_smul,smul_eq_mul,hr.1 h,← ew h]
    field_simp
    ring

theorem orthTower (hp : ∀ a b, P a b = P b a) (hq : ∀ a b, Q a b = Q b a)
    (hu : u ∈ tower P Q f n) (hv : v ∈ Eigenspace P Q f n) : P v u = 0 := by
  obtain ⟨w,_,ew⟩ := resolveTower hu le_rfl
  rw [← ew v,hq v w,hp v w,hv.1,sub_self]

theorem towerBound (hp : ∀ a b, P a b = P b a) (hq : ∀ a b, Q a b = Q b a)
    (hn : ∀ a, 0 ≤ P a a) (hu : u ∈ tower P Q f n) :
    ∃ l ∈ tower P Q f n, P f l = 0 ∧ P u l = P l l ∧
      0 ≤ Q u u + 5/16*P u u + P l l := by
  induction n generalizing u with
  | zero =>
    rw [tower,Submodule.mem_bot] at hu
    subst u
    exact ⟨0,Submodule.zero_mem _,by simp⟩
  | succ k ih =>
    rw [tower] at hu ⊢
    obtain ⟨w,hw,v,hv,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨l,hl,hfl,hwl,hb⟩ := ih hw
    have vw := orthTower hp hq hw hv
    have wv := (hp w v).trans vw
    have vl := orthTower hp hq hl hv
    have qwv : Q w v = 0 := by rw [hv.1,wv,mul_zero]
    have qvw := (hq v w).trans qwv
    by_cases e : k = 1
    · subst k
      refine ⟨l+v,Submodule.mem_sup.mpr ⟨l,hl,v,hv,rfl⟩,by rw [map_add,hfl,hv.2 rfl,zero_add],?_,?_⟩
      · simp only [map_add,LinearMap.add_apply,wv,hwl,(hp l v).trans vl]
      · simp only [map_add,LinearMap.add_apply,vw,wv,qvw,qwv,vl,(hp l v).trans vl,hv.1 v]
        have eg : legendre 1 = -1/2 := by norm_num [legendre,Nat.centralBinom,Nat.choose]
        rw [eg]
        linarith [hn v]
    · refine ⟨l,Submodule.mem_sup_left hl,hfl,by rw [map_add,LinearMap.add_apply,hwl,vl,add_zero],?_⟩
      have ek : -(5/16) ≤ legendre k := by
        by_cases a : 3 ≤ k
        · exact (abs_le.mp (legendre_decay k a)).1
        have : k = 0 ∨ k = 2 := by omega
        rcases this with rfl|rfl <;> norm_num [legendre,Nat.centralBinom,Nat.choose]
      simp only [map_add,LinearMap.add_apply,vw,wv,qvw,qwv,hv.1 v]
      linarith [mul_le_mul_of_nonneg_right ek (hn v)]

end ProjectiveMomentLifting.JointBound
