import ProjectiveMomentLifting.RealTestSpin

noncomputable section
open Real
namespace ProjectiveMomentLifting.JointBound
set_option maxHeartbeats 1200000

def Admissible (f : Space → ℝ) : Prop :=
  ∀ v : Fin 3 → Space, Orthonormal ℝ v → |f (v 0)+f (v 1)+f (v 2)| ≤ 1

def turnBy (i : ℕ) (x : Space) := (spin (i*(π/6))).val x
def reflectY (x : Space) := point (x 0) (-x 1) (x 2)
def reflectZ (x : Space) := point (x 0) (x 1) (-x 2)
def foldSign (s : Space → Space) (f : Space → ℝ) (x : Space) := (f x+f (s x))/2
def cyclic (f : Space → ℝ) (x : Space) := alternate (fun i => f (turnBy i x))
def sym (f : Space → ℝ) := foldSign reflectY (cyclic (foldSign reflectZ f))

theorem point_cont {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => point (a x) (b x) (c x)) := by
  change Continuous (fun x => (![a x,b x,c x] : Fin 3 → ℝ))
  apply continuous_pi
  intro i
  fin_cases i <;> assumption

theorem symCont {f : Space → ℝ} (hf : Continuous f) : Continuous (sym f) := by
  have cp (i : Fin 3) : Continuous (fun x : Space => x i) := (EuclideanSpace.proj i).continuous
  have cy : Continuous reflectY := point_cont (cp 0) (cp 1).neg (cp 2)
  have cz : Continuous reflectZ := point_cont (cp 0) (cp 1) (cp 2).neg
  have ct (i : ℕ) : Continuous (turnBy i) := (spin _).val.continuous
  have h : Continuous (foldSign reflectZ f) := (hf.add (hf.comp cz)).div_const _
  have k : Continuous (cyclic (foldSign reflectZ f)) := by
    unfold cyclic alternate
    fun_prop
  exact (k.add (k.comp cy)).div_const _

theorem foldBound {s : Space → Space} (hs : ∀ x y, @inner ℝ Space _ (s x) (s y) =
    @inner ℝ Space _ x y) {f : Space → ℝ} (hf : Admissible f) :
    Admissible (foldSign s f) := by
  intro v hv
  have h : Orthonormal ℝ (fun i => s (v i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (hs _ _).trans (orthonormal_iff_ite.mp hv i j)
  have a := abs_le.mp (hf _ h)
  have b := abs_le.mp (hf _ hv)
  unfold foldSign
  rw [abs_le]
  constructor <;> linarith

theorem symBound {f : Space → ℝ} (hf : Admissible f) : Admissible (sym f) := by
  have h : Admissible (foldSign reflectZ f) := foldBound (by
    intro x y
    rw [← dot_inner,← dot_inner]
    simp [dot,unpack,reflectZ,point]) hf
  apply foldBound (by
    intro x y
    rw [← dot_inner,← dot_inner]
    simp [dot,unpack,reflectY,point])
  intro v hv
  have b (i : ℕ) := abs_le.mp (h _ (OrbitLaw.rotate_basis hv (spin (i*(π/6)))))
  unfold cyclic alternate turnBy
  rw [abs_le]
  constructor <;> linarith only [b 0,b 1,b 2,b 3,b 4,b 5]

theorem turnZero (x : Space) : turnBy 0 x = x := by
  ext i; fin_cases i <;> simp [turnBy,spin_apply,point]

theorem turnSix (x : Space) : turnBy 6 x = -reflectZ x := by
  ext i
  fin_cases i <;> norm_num [turnBy,spin_apply,point,reflectZ,show (6:ℝ)*(π/6)=π by ring]

theorem reflectTwice (x : Space) : reflectZ (reflectZ x) = x := by
  ext i; fin_cases i <;> simp [reflectZ,point]

theorem cyclicStep {f : Space → ℝ} (he : ∀ x, f (-x) = f x) (x : Space) :
    cyclic (foldSign reflectZ f) (turnBy 1 x) = -cyclic (foldSign reflectZ f) x := by
  have e (i : ℕ) : turnBy i (turnBy 1 x) = turnBy (i+1) x := by
    unfold turnBy
    rw [← spin_add,Nat.cast_add,Nat.cast_one,add_mul]
  have z : foldSign reflectZ f (turnBy 6 x) = foldSign reflectZ f x := by
    have h : reflectZ (-reflectZ x) = -x := by
      ext i; fin_cases i <;> simp [reflectZ,point]
    rw [turnSix]
    unfold foldSign
    rw [h,he,he,add_comm]
  unfold cyclic alternate
  simp only [e,show (5:ℕ)+1=6 by rfl,z,turnZero]
  ring

theorem symStep {f : Space → ℝ} (he : ∀ x, f (-x) = f x) (x : Space) :
    sym f (turnBy 1 x) = -sym f x := by
  have e : turnBy 1 (reflectY (turnBy 1 x)) = reflectY x := by
    ext i
    fin_cases i <;> simp [reflectY,turnBy,spin_apply,point]
    all_goals ring_nf
    all_goals norm_num [Real.sq_sqrt]
    all_goals ring
  have h := cyclicStep he (reflectY (turnBy 1 x))
  rw [e] at h
  unfold sym
  change (cyclic _ _ + cyclic _ _)/2 = -((cyclic _ _ + cyclic _ _)/2)
  rw [cyclicStep he]
  linarith

theorem symY (f : Space → ℝ) (x : Space) : sym f (reflectY x) = sym f x := by
  have e : reflectY (reflectY x) = x := by ext i; fin_cases i <;> simp [reflectY,point]
  unfold sym foldSign
  rw [e,add_comm]

theorem symZ (f : Space → ℝ) (x : Space) : sym f (reflectZ x) = sym f x := by
  have e (i : ℕ) (y : Space) : turnBy i (reflectZ y) = reflectZ (turnBy i y) := by
    ext j; fin_cases j <;> simp [turnBy,reflectZ,spin_apply,point]
  have h (y : Space) : foldSign reflectZ f (reflectZ y) = foldSign reflectZ f y := by
    unfold foldSign; rw [reflectTwice,add_comm]
  have k : reflectY (reflectZ x) = reflectZ (reflectY x) := by
    ext j; fin_cases j <;> simp [reflectY,reflectZ,point]
  unfold sym
  change (cyclic _ _ + cyclic _ _)/2 = (cyclic _ _ + cyclic _ _)/2
  simp only [cyclic,alternate,k,e,h]

theorem symNeg {f : Space → ℝ} (he : ∀ x, f (-x) = f x) (x : Space) :
    sym f (-x) = sym f x := by
  have e (y : Space) : reflectZ (-y) = -reflectZ y := by
    ext j; fin_cases j <;> simp [reflectZ,point]
  have k : reflectY (-x) = -reflectY x := by
    ext j; fin_cases j <;> simp [reflectY,point]
  simp only [sym,foldSign,cyclic,alternate,turnBy,k,map_neg,e,he]

end ProjectiveMomentLifting.JointBound
