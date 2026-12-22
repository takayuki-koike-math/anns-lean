module

public import ANNSUedaBridge.PerezPeriodicConstruction

/-! # ANNS III.3.27. Periodic points on the compactum of III.3.18 -/

@[expose] public section
noncomputable section
open Set Function
namespace ANNS.ChapterIII.Dynamics.Perez

variable {K U : Set ℂ} {θ : ℝ} {f : OpenPartialHomeomorph ℂ ℂ}

/-- For each compactum constructed in III.3.18, the origin is the only
periodic point when the multiplier is an irrational rotation. The geometric
data in DiscLimit do not include a rotation number comparison. -/
theorem proposition_3_27 (seq : DiscLimit f U θ K) (hu : Admissible f U)
    (hk : SiegelCompactum f K) (hv : K ⊆ closure U) (hi : Irrational θ) :
    {x ∈ K | ∃ q : ℕ, 0 < q ∧ IsPeriodicPt f q x} = {0} :=
  periodic_set_of_disc_limit seq hu hk hv hi

end ANNS.ChapterIII.Dynamics.Perez
