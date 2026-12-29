import ProjectiveMomentLifting.Transport
import ProjectiveMomentLifting.Triangles

noncomputable section
namespace ProjectiveMomentLifting.Matching
open Transport

variable {n : ℕ}

def certificate : (Index n → ℂ) → ℝ := Triangles.f ∘ head

theorem basis_bound (b : Bases ℂ n) :
    |basisSum b.val certificate| ≤ 2 := by
  obtain ⟨h,k,l⟩ := projected_frame b.property
  exact (show Triangles.Frame Finset.univ (fun i => head (b.val i)) from ⟨h,k,l⟩).all_bases

theorem separation (n : ℕ) : target positive (certificate ∘ embed ℂ n) = 6 := by
  have eval (p : Plane) : certificate (embed ℂ n (pureRow p)) = Triangles.f
      (Triangles.realRow p.1 p.2) := by
    simp [certificate, head, embed, coords, pureRow, Triangles.realRow]
  simp only [target, average, Function.comp_apply, eval, positive, Trine.rotate, turn]
  simpa only [Triangles.gap, Triangles.plus, Triangles.minus, Triangles.a0, Triangles.a1,
    Triangles.a2, Triangles.b0, Triangles.b1, Triangles.b2, e, g, k, neg_zero, neg_neg,
    neg_div] using Triangles.gap_f

theorem full_cost (n : ℕ) : IsLeast (Costs ℂ n) 3 ∧ IsLeast (Costs ℝ n) 3 :=
  ⟨optimal_of_certificate certificate basis_bound (separation n),
   optimal_real_of_complex_certificate certificate basis_bound (separation n)⟩

/-- Competitors need only agree on continuous phase-invariant tests.
Their variation is bounded on these basis sums with the uniform norm. -/
def ProjectiveCosts (K : Type*) [RCLike K] (n : ℕ) : Set ℝ :=
  {C | ∃ L : (Bases K n → ℝ) → ℝ,
    ∀ g : (Index n → K) → ℝ, Continuous g → (∀ z : K, ‖z‖ = 1 → ∀ x, g (z • x) = g x) →
      L (fun b => basisSum b.val g) = target positive (g ∘ embed K n) ∧
      ∀ m : ℝ, 0 ≤ m → (∀ b : Bases K n, |basisSum b.val g| ≤ m) →
        |L (fun b => basisSum b.val g)| ≤ C * m}

theorem upper (K : Type*) [RCLike K] (n : ℕ) : 3 ∈ ProjectiveCosts K n :=
  ⟨plan, fun g _ _ => ⟨plan_transport g, plan_bound _⟩⟩

theorem attainable {K : Type*} [RCLike K] (g : (Index n → K) → ℝ)
    (hc : Continuous g) (hp : ∀ z : K, ‖z‖ = 1 → ∀ x, g (z • x) = g x)
    (hb : ∀ b : Bases K n, |basisSum b.val g| ≤ 2)
    (ht : target positive (g ∘ embed K n) = 6) :
    IsLeast (ProjectiveCosts K n) 3 := by
  refine ⟨upper K n, ?_⟩
  rintro C ⟨L,hL⟩
  obtain ⟨hl,hm⟩ := hL g hc hp
  have h := hm 2 (by norm_num) hb
  rw [hl, ht, abs_of_pos (by norm_num : (0:ℝ) < 6)] at h
  linarith

theorem continuous_certificate : Continuous (certificate (n := n)) :=
  Triangles.continuous_f.comp ((continuous_apply _).prodMk (continuous_apply _))

theorem phase (z : ℂ) (hz : ‖z‖ = 1) (x : Index n → ℂ) :
    certificate (z • x) = certificate x :=
  Triangles.phase (head x) z hz

theorem exact_complex (n : ℕ) : IsLeast (ProjectiveCosts ℂ n) 3 :=
  attainable certificate continuous_certificate phase basis_bound (separation n)

theorem exact_real (n : ℕ) : IsLeast (ProjectiveCosts ℝ n) 3 := by
  apply attainable (certificate ∘ complexify)
  · exact continuous_certificate.comp (continuous_pi fun i =>
      Complex.continuous_ofReal.comp (continuous_apply i))
  · intro z hz x
    have he : complexify (z • x) = (z : ℂ) • complexify x := by
      funext i
      simp [complexify]
    simp only [Function.comp_apply, he]
    exact phase _ (by simpa using hz) _
  · intro b
    exact basis_bound ⟨_, complexify_basis b.property⟩
  · have he : (certificate ∘ complexify) ∘ embed ℝ n = certificate ∘ embed ℂ n := by
      funext v
      simp only [Function.comp_apply, complexify_embed]
    rw [he]
    exact separation n

end ProjectiveMomentLifting.Matching
