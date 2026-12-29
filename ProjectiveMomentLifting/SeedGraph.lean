import ProjectiveMomentLifting.Residues

/-! Integral evaluation on a cubic and two successive quadratic extensions.
The graph presentation avoids any choice of normal form for ring elements. -/
noncomputable section
namespace ProjectiveMomentLifting.SeedGraph
open Orbit Curves Real

variable (F : Type*) [Field F]

structure Graph where
  rel : ℝ → F → Prop
  one : rel 1 1
  zero : rel 0 0
  add : ∀ {x y a b}, rel x a → rel y b → rel (x+y) (a+b)
  neg : ∀ {x a}, rel x a → rel (-x) (-a)
  mul : ∀ {x y a b}, rel x a → rel y b → rel (x*y) (a*b)

variable {F} (g : Graph F)

def Faithful := ∀ t, g.rel 0 t → t = 0

def domain : Subring ℝ where
  carrier := {x | ∃ t, g.rel x t}
  one_mem' := ⟨1,g.one⟩
  zero_mem' := ⟨0,g.zero⟩
  mul_mem' := by rintro x y ⟨a,h⟩ ⟨b,k⟩;exact ⟨_,g.mul h k⟩
  add_mem' := by rintro x y ⟨a,h⟩ ⟨b,k⟩;exact ⟨_,g.add h k⟩
  neg_mem' := by rintro x ⟨a,h⟩;exact ⟨_,g.neg h⟩

def image (x : domain g) : F := Classical.choose (show ∃ t, g.rel x t from x.property)

theorem graph (x : domain g) : g.rel x (image g x) :=
  Classical.choose_spec (show ∃ t, g.rel x t from x.property)

theorem unique (h : Faithful g) (x : domain g) {t : F} (ht : g.rel x t) :
    image g x = t := by
  have e := g.add (graph g x) (g.neg ht)
  rw [add_neg_cancel] at e
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg];exact h _ e)

def hom (h : Faithful g) : domain g →+* F where
  toFun := image g
  map_zero' := unique g h _ g.zero
  map_one' := unique g h _ g.one
  map_add' x y := unique g h _ (g.add (graph g x) (graph g y))
  map_mul' x y := unique g h _ (g.mul (graph g x) (graph g y))

def quad (w : ℝ) (v : F) (he : g.rel (w^2) (v^2)) : Graph F where
  rel x y := ∃ a b i j, g.rel a i ∧ g.rel b j ∧ x = a+b*w ∧ y = i+j*v
  one := ⟨1,0,1,0,g.one,g.zero,by ring,by ring⟩
  zero := ⟨0,0,0,0,g.zero,g.zero,by ring,by ring⟩
  add := by
    rintro _ _ _ _ ⟨a,b,i,j,ha,hb,rfl,rfl⟩ ⟨c,d,k,l,hc,hd,rfl,rfl⟩
    exact ⟨_,_,_,_,g.add ha hc,g.add hb hd,by ring,by ring⟩
  neg := by
    rintro _ _ ⟨a,b,i,j,ha,hb,rfl,rfl⟩
    exact ⟨_,_,_,_,g.neg ha,g.neg hb,by ring,by ring⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,i,j,ha,hb,rfl,rfl⟩ ⟨c,d,k,l,hc,hd,rfl,rfl⟩
    exact ⟨_,_,_,_,g.add (g.mul ha hc) (g.mul (g.mul hb hd) he),
      g.add (g.mul ha hd) (g.mul hb hc),by ring,by ring⟩

variable {w : ℝ} {v : F} (he : g.rel (w^2) (v^2))

theorem extend {x : ℝ} {y : F} (h : g.rel x y) :
    (quad g w v he).rel x y := ⟨_,0,_,0,h,g.zero,by ring,by ring⟩

theorem root : (quad g w v he).rel w v := ⟨0,1,0,1,g.zero,g.one,by ring,by ring⟩

theorem faithful_quad (hg : Faithful g)
    (hi : ∀ {a b i j}, g.rel a i → g.rel b j → a+b*w = 0 → a = 0 ∧ b = 0) :
    Faithful (quad g w v he) := by
  rintro _ ⟨a,b,i,j,ha,hb,e,rfl⟩
  obtain ⟨rfl,rfl⟩ := hi ha hb e.symm
  rw [hg _ ha,hg _ hb,zero_mul,zero_add]

theorem cubic_mul {K : Type*} [CommRing K] (x : K) (hx : x^3 = -2*x^2+8*x+12)
    (a b c d e f : ℤ) :
    ((a:K)+b*x+c*x^2)*(d+e*x+f*x^2) =
      ((↑(a*d+12*(b*f+c*e)-24*c*f) : K) +
       ↑(a*e+b*d+8*(b*f+c*e)-4*c*f)*x +
       ↑(a*f+b*e+c*d-2*(b*f+c*e)+12*c*f)*x^2) := by
  push_cast
  linear_combination ((b:K)*f+c*e+c*f*(x-2))*hx

def bottom (u : ℝ) (t : F) (hu : u^3 = -2*u^2+8*u+12)
    (ht : t^3 = -2*t^2+8*t+12) : Graph F where
  rel x y := ∃ a b c : ℤ, x = a + b*u + c*u^2 ∧ y = a + b*t + c*t^2
  zero := ⟨0,0,0,by simp,by simp⟩
  one := ⟨1,0,0,by simp,by simp⟩
  add := by
    rintro _ _ _ _ ⟨a,b,c,rfl,rfl⟩ ⟨d,e,f,rfl,rfl⟩
    exact ⟨a+d,b+e,c+f,by push_cast; ring,by push_cast; ring⟩
  neg := by
    rintro _ _ ⟨a,b,c,rfl,rfl⟩
    exact ⟨-a,-b,-c,by push_cast; ring,by push_cast; ring⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,c,rfl,rfl⟩ ⟨d,e,f,rfl,rfl⟩
    exact ⟨_,_,_,cubic_mul u hu a b c d e f,cubic_mul t ht a b c d e f⟩

def Low (u x : ℝ) := ∃ a b c : ℤ, x = a + b*u + c*u^2
def Mid (u x : ℝ) := ∃ a b : ℝ, Low u a ∧ Low u b ∧ x = a + b*√3

structure Independent (u : ℝ) : Prop where
  base : ∀ {a b c : ℤ}, (a:ℝ) + b*u + c*u^2 = 0 → a = 0 ∧ b = 0 ∧ c = 0
  first : ∀ {a b}, Low u a → Low u b → a + b*√3 = 0 → a = 0 ∧ b = 0
  second : ∀ {a b}, Mid u a → Mid u b → a + b*√33 = 0 → a = 0 ∧ b = 0

theorem specialization {p : Params} [Fact p.p.Prime] (h : Arithmetic p)
    (hi : Independent (2*rho)) :
    ∃ (S : Subring ℝ) (φ : S →+* ZMod p.p),
    (∃ h : (√3:ℝ) ∈ S, φ ⟨_,h⟩ = p.r) ∧
    (∃ h : (√33:ℝ) ∈ S, φ ⟨_,h⟩ = p.s) ∧
    (∃ h : 2*rho ∈ S, φ ⟨_,h⟩ = 2*p.t) := by
  let u := 2*rho
  let t : ZMod p.p := 2*p.t
  have hu : u^3 = -2*u^2+8*u+12 := by
    have hr := rho_spec.2
    unfold cubic at hr
    unfold u
    linear_combination 4*hr
  have hv := h.valid
  simp only [Params.valid,Bool.and_eq_true,beq_iff_eq] at hv
  have ht : t^3 = -2*t^2+8*t+12 := by
    have he := congrArg (Nat.cast : ℕ → ZMod p.p) hv.1.1.2
    rw [← CharP.cast_eq_mod _ p.p,← CharP.cast_eq_mod _ p.p] at he
    push_cast at he
    unfold t
    linear_combination 4*he
  have hr : (p.r : ZMod p.p)^2 = 3 := by
    have he := congrArg (Nat.cast : ℕ → ZMod p.p) hv.1.1.1.1.2
    rw [← CharP.cast_eq_mod _ p.p] at he
    push_cast at he
    exact he
  have hs : (p.s : ZMod p.p)^2 = 33 := by
    have he := congrArg (Nat.cast : ℕ → ZMod p.p) hv.1.1.1.2
    rw [← CharP.cast_eq_mod _ p.p] at he
    push_cast at he
    exact he
  let g := bottom u t hu ht
  have hg : Faithful g := by
    rintro _ ⟨a,b,c,he,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := hi.base (a := a) (b := b) (c := c) he.symm
    simp
  have hlow {x y} (hxy : g.rel x y) : Low u x := by
    obtain ⟨a,b,c,hx,_⟩ := hxy
    exact ⟨a,b,c,hx⟩
  have ha : g.rel ((√3)^2) ((p.r : ZMod p.p)^2) := by
    rw [hr,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    exact ⟨3,0,0,by norm_num,by norm_num⟩
  let l := quad g _ _ ha
  have hl : Faithful l := faithful_quad g ha hg fun hx hy =>
    hi.first (hlow hx) (hlow hy)
  have hmid {x y} (hxy : l.rel x y) : Mid u x := by
    obtain ⟨a,b,i,j,ha,hb,hx,_⟩ := hxy
    exact ⟨a,b,hlow ha,hlow hb,hx⟩
  have hb : l.rel ((√33)^2) ((p.s : ZMod p.p)^2) := by
    rw [hs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]
    exact extend g ha ⟨33,0,0,by norm_num,by norm_num⟩
  let m := quad l _ _ hb
  have hm : Faithful m := faithful_quad l hb hl fun hx hy =>
    hi.second (hmid hx) (hmid hy)
  have gen : g.rel u t := ⟨0,1,0,by simp,by simp⟩
  have aux {x y} (h : m.rel x y) : ∃ hx : x ∈ domain m, hom m hm ⟨x,hx⟩ = y :=
    ⟨⟨y,h⟩,unique m hm _ h⟩
  exact ⟨domain m,hom m hm,aux (extend l hb (root g ha)),aux (root l hb),
    aux (extend l hb (extend g ha gen))⟩

end ProjectiveMomentLifting.SeedGraph
