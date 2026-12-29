import ProjectiveMomentLifting.Borel

noncomputable section
namespace ProjectiveMomentLifting.Selection
open Grouped Borel CountableLift Filter Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Signed measures on the uniform Borel test space, specified via
bounded convergence. The indicator evaluations are countably additive. -/
def measures (Q : Submodule ℝ (F X)) : Submodule ℝ (F X →L[ℝ] ℝ) where
  carrier := {σ | σ ∈ annihilator (F := F X) Q ∧ Regular (tests X) σ}
  zero_mem' := ⟨(annihilator (F := F X) Q).zero_mem, fun _ _ _ => tendsto_const_nhds⟩
  add_mem' := by
    rintro σ τ ⟨h,h'⟩ ⟨k,k'⟩
    refine ⟨(annihilator (F := F X) Q).add_mem h k, fun f g hf => ?_⟩
    exact (h' f g hf).add (k' f g hf)
  smul_mem' := by
    rintro c σ ⟨h,h'⟩
    refine ⟨(annihilator (F := F X) Q).smul_mem c h, fun f g hf => ?_⟩
    exact (h' f g hf).const_mul c

def constants (Y : Type*) [MeasurableSpace Y] : Submodule ℝ (F Y) :=
  Submodule.span ℝ {one Y}

variable {Q : Submodule ℝ (F X)} {S : F X →ₗ[ℝ] F Y} {U V : ℝ}

theorem additivity (σ : measures Q) (s : ℕ → Set X)
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => σ.val (indicator (s i))) (σ.val (indicator (⋃ i, s i))) :=
  countable_additivity (tests X) _ σ.property.2 s hm hd

def tv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (σ : V →L[ℝ] ℝ) := ‖σ‖

theorem partitions (σ : measures Q) {ι : Type*} (s : ι → Set X) (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (t : Finset ι) :
    ∑ i ∈ t, |σ.val (indicator (s i))| ≤ tv (F X) σ.val :=
  variation (tests X) _ s hm hd t

def selection (Q : Submodule ℝ (F X)) (S : F X →ₗ[ℝ] F Y) (C : ℝ) :=
  ∃ R : measures Q →ₗ[ℝ] measures (constants Y), ∀ σ, tv (F Y) (R σ).val ≤ C * tv (F X) σ.val ∧
     (R σ).val (one Y) = 0 ∧ ∀ f, (R σ).val (S f) = σ.val f

theorem restrict (k : Split (F := F X) (G := F Y) Q (one Y) S U V) (hu : 0 ≤ U)
    (hk : ∀ σ : annihilator (F := F X) Q, Regular (tests X) σ.val → Regular (tests Y) (k.lift σ)) :
    selection Q S U := by
  let L : measures Q →ₗ[ℝ] annihilator (F := F X) Q :=
    { toFun := fun σ => ⟨σ.val, σ.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have mem (σ : measures Q) : k.lift (L σ) ∈ measures (constants Y) := by
    refine ⟨?_,hk _ σ.property.2⟩
    intro g hg
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hg
    rw [map_smul,k.zero_mass,smul_zero]
  let R := (k.lift.comp L).codRestrict (measures (constants Y)) mem
  exact ⟨R, fun σ => ⟨k.lift_bound hu (L σ), k.zero_mass (L σ), k.right_inverse (L σ)⟩⟩

theorem grouped {p : Plan} (m : Marginals p Q (one Y) (one X) S)
    (ha : Kernel (tests X) (tests Y) m.A.op) (hb : Kernel (tests X) (tests Y) m.B.op) :
    selection Q S (1+p.L) ∧ selection Q S 4 := by
  have h := restrict m.split (by linarith [p.bounds.1])
    (grouped_regular (tests X) (tests Y) m ha hb)
  refine ⟨h,?_⟩
  obtain ⟨R,hr⟩ := h
  exact ⟨R, fun σ => ⟨(hr σ).1.trans (mul_le_mul_of_nonneg_right p.bounds.2.1 (show 0 ≤ tv (F X) σ.val from norm_nonneg _)), (hr σ).2⟩⟩

theorem exceptional (m : Patch Q (one Y) (one X) S)
    (ha : Kernel (tests X) (tests Y) m.A.op)
    (hb : Kernel (tests X) (tests Y) m.tail.op)
    (hc : Kernel (tests X) (tests Y) m.pair.op) :
    selection Q S 4 :=
  restrict m.split (by norm_num) (patch_regular (tests X) (tests Y) m ha hb hc)

end ProjectiveMomentLifting.Selection
