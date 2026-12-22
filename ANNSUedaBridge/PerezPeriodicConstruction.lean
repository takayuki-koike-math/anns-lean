module

public import ANNSUedaBridge.PerezPeriodicLimit
public import ANNSUedaBridge.PerezConstructedCompactum

/-! # ANNS v1.2, III.3.27. The compactum produced by the actual disc sequence of III.3.18 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez

open TopologicalSpace
variable {K U : Set ℂ} {f : OpenPartialHomeomorph ℂ ℂ} {θ : ℝ}

/-- In particular the conclusion holds for the compactum of III.3.18, starting
with just an admissible domain and the specified irrational multiplier. -/
theorem disc_limit_periodic (hu : Admissible f U) (hd : deriv f 0 = multiplier θ)
    (hi : Irrational θ) :
    ∃ K : Set ℂ, DiscLimit f U θ K ∧ SiegelCompactum f K ∧
      K ⊆ closure U ∧ (K ∩ frontier U).Nonempty ∧
      {x ∈ K | ∃ q : ℕ, 0 < q ∧ IsPeriodicPt f q x} = {0} := by
  obtain ⟨K,hk,hv,hit,seq⟩ := compactum_with_disc_limit hu hd
  exact ⟨K,seq,hk,hv,hit,periodic_set_of_disc_limit seq hu hk hv hi⟩

end ANNS.ChapterIII.Dynamics.Perez
