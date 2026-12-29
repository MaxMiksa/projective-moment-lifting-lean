import ProjectiveMomentLifting.CompressionBound
import ProjectiveMomentLifting.LocalFit

noncomputable section
namespace ProjectiveMomentLifting.Sampling
open Rates Finite Filter Asymptotics

variable {K : Type} [RCLike K] {d N : ℕ}

local instance : InnerProductSpace ℝ (Feature K d) :=
  InnerProductSpace.rclikeToReal K _

theorem upper (hn : admissible d N) (hc : Centering K d N) :
    Cquot K d ≤ 2 + slack d N + empirical N := by
  apply quotient_bound hn
  intro f hf r hr h
  obtain ⟨A,ha,hu,ht⟩ := hc f hf r hr h
  obtain ⟨c,hc⟩ := residual_frames hr h A
  have hd : Module.finrank K (Space K d) = d := finrank_euclideanSpace_fin
  have fit := LocalFit.fits (P := feature)
    (fun x y _ _ => feature_inner x y) (residual_measurable hf A r) hu
    (c := c) (by rw [hd]; exact hc) ht (by rw [hd]; exact hn)
    liftPoint (fun x => vector_unit x.property)
  rw [hd] at fit
  exact error_of_fit ha hr hn.1 fit

theorem asymptotic (K : Type) [RCLike K] (n : ℕ) (hn : n = 2 ∨ n = 1)
    (hs : GammaRatio.shape K = 1/(n:ℝ))
    (hc : ∀ d N, admissible d N → Centering K d N) :
    (fun d => Cquot K d - 2) =O[atTop] rate ∧ Tendsto (Cquot K) atTop (nhds 2) :=
  Intervals.asymptotic K n hn hs (fun d N h => upper h (hc d N h))

end ProjectiveMomentLifting.Sampling
