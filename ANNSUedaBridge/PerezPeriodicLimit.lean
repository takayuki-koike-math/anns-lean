module

public import ANNS.ChapterIII.PerezPeriodicPoint
public import ANNSUedaBridge.PerezDiscLimitOrbits

/-! # ANNS v1.2, III.3.27. The only periodic point in a compactum constructed as in III.3.18 -/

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

variable {K U : Set ℂ} {f : OpenPartialHomeomorph ℂ ℂ} {θ : ℝ}

/-- The only hypothesis about how K was obtained is the geometric approximating
sequence of III.3.18. The rotation class follows from (265) and (266). -/
theorem periodic_of_disc_limit (seq : DiscLimit f U θ K) (hu : Admissible f U)
    (hk : SiegelCompactum f K) (hv : K ⊆ closure U) (hi : Irrational θ)
    {q : ℕ} (hq : 0 < q) {x : ℂ} (hx : x ∈ K) :
    IsPeriodicPt f q x ↔ x = 0 := by
  obtain ⟨h,hh,rot⟩ := (seq.external_angle hu hk hv).rotation_of_266
  exact periodic_of_266 hh hk hi rot hq hx

theorem periodic_set_of_disc_limit (seq : DiscLimit f U θ K) (hu : Admissible f U)
    (hk : SiegelCompactum f K) (hv : K ⊆ closure U) (hi : Irrational θ) :
    {x ∈ K | ∃ q : ℕ, 0 < q ∧ IsPeriodicPt f q x} = {0} := by
  obtain ⟨h,hh,rot⟩ := (seq.external_angle hu hk hv).rotation_of_266
  exact periodic_set_of_266 hh hk hi rot

end ANNS.ChapterIII.Dynamics.Perez
