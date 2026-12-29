import ProjectiveMomentLifting.AngularOperations

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Code := ℤ × ℤ

def radix : ℤ := 2^1540

def enc : P → ℤ
  | [] => 0
  | z::p => z + radix * enc p

def size : P → ℤ
  | [] => 0
  | z::p => |z| + size p

theorem size_nn (p : P) : 0 ≤ size p := by
  induction p with
  | nil => exact le_rfl
  | cons z p ih => exact add_nonneg (abs_nonneg _) ih

theorem unique (p q : P) (e : enc p = enc q) (s : size p + size q < radix) (x : ℝ) :
    ev x p = ev x q := by
  have step (a b : ℤ) (l k : P)
      (he : a + radix*enc l = b + radix*enc k)
      (hs : |a| + size l + (|b| + size k) < radix) : a = b ∧ enc l = enc k := by
    have h : |a-b| < radix := (abs_sub _ _).trans_lt (by linarith [size_nn l,size_nn k])
    have hd : radix ∣ a-b := ⟨enc k-enc l,by linarith⟩
    have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      have hr : 0 < radix := by norm_num [radix]
      rw [abs_lt] at h
      omega)
    have hr : 0 < radix := by norm_num [radix]
    exact ⟨by omega,mul_left_cancel₀ hr.ne' (by linarith)⟩
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b k ih =>
      simp only [enc,size] at e s
      obtain ⟨h1,h2⟩ := step 0 b [] k (by simp [enc,e.symm]) (by simpa [size] using s)
      rw [ev,ev,← h1,← ih h2 (by simp only [size] at *; linarith [abs_nonneg b])]
      simp [ev]
  | cons a l ih =>
    cases q with
    | nil =>
      simp only [enc,size] at e s
      obtain ⟨h1,h2⟩ := step a 0 l [] (by simpa [enc] using e) (by simpa [size] using s)
      rw [ev,ev,h1,ih _ h2 (by simp only [size] at *; linarith [abs_nonneg a])]
      simp [ev]
    | cons b k =>
      simp only [enc,size] at e s
      obtain ⟨h1,h2⟩ := step a b l k e s
      rw [ev,ev,h1,ih _ h2 (by linarith [abs_nonneg a,abs_nonneg b])]

def Represents (p : P) (c : Code) : Prop := enc p = c.1 ∧ size p ≤ c.2
def pack (p : P) : Code := (enc p,size p)
def cp (a b : Code) : Code := (a.1+b.1,a.2+b.2)
def cs (z : ℤ) (a : Code) : Code := (z*a.1,|z| *a.2)
def ct (a b : Code) : Code := (a.1*b.1,a.2*b.2)

theorem plus_bound (p q : P) :
    enc (plus p q) = enc p + enc q ∧ size (plus p q) ≤ size p + size q := by
  induction p generalizing q with
  | nil => simp [enc,plus,size]
  | cons a l ih =>
    cases q with
    | nil => simp [enc,plus,size]
    | cons b k =>
      simp only [plus,enc,size,(ih k).1]
      exact ⟨by ring,by linarith [(ih k).2,abs_add_le a b]⟩

theorem scale_bound (z : ℤ) (p : P) :
    enc (scale z p) = z * enc p ∧ size (scale z p) = |z| * size p := by
  induction p with
  | nil => simp [enc,scale,size]
  | cons a l ih =>
    simp only [scale,enc,size,ih.1,ih.2,abs_mul]
    constructor <;> ring

theorem times_bound (p q : P) :
    enc (times p q) = enc p * enc q ∧ size (times p q) ≤ size p * size q := by
  induction p with
  | nil => simp [enc,times,size]
  | cons a l ih =>
    rw [times]
    have h := plus_bound (scale a q) (0::times l q)
    simp only [enc,size,(scale_bound a q).1,(scale_bound a q).2,ih.1,abs_zero] at h
    simp only [enc,size]
    exact ⟨by rw [h.1]; ring,by linarith [h.2,ih.2]⟩

variable {p q : P} {a b : Code}

theorem pack_ok (p : P) : Represents p (pack p) := ⟨rfl,le_rfl⟩
theorem rp (h : Represents p a) (k : Represents q b) : Represents (plus p q) (cp a b) :=
  ⟨(plus_bound p q).1.trans (congrArg₂ (·+·) h.1 k.1),
    (plus_bound p q).2.trans (add_le_add h.2 k.2)⟩
theorem rs (z : ℤ) (h : Represents p a) : Represents (scale z p) (cs z a) :=
  ⟨(scale_bound z p).1.trans (congrArg (z*·) h.1), by
    rw [(scale_bound z p).2]; exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg z)⟩
theorem rt (h : Represents p a) (k : Represents q b) : Represents (times p q) (ct a b) :=
  ⟨(times_bound p q).1.trans (congrArg₂ (·*·) h.1 k.1),
    (times_bound p q).2.trans (mul_le_mul h.2 k.2 (size_nn q) ((size_nn p).trans h.2))⟩

end ProjectiveMomentLifting.JointBound.Sector
