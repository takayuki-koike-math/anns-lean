module

public import ANNS.ChapterIII.NodeSmoothLocus
public import ANNS.ChapterIII.VanishingUnion

/-! # ANNS III.2.31(iii). The global equation generates the full vanishing ideal of the axes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace Node

open Atlas


theorem vanishing : J = A.vanishing (axis 0 ∪ axis 1) := by
  apply J.ext_stalk
  intro p
  rw [vanishing_atPoint,idealStalk_union]
  change _ = (B 0).atPoint p ⊓ (B 1).atPoint p
  rcases zero_or p with h|h|h
  · rw [h,axis_ideal,axis_ideal]
    exact intersection
  · have hn : p ∉ (B 1).support := (axis_support 1).symm ▸ h
    rw [agree_zero p h,(B 1).off_support hn,inf_top_eq]
  have hn : p ∉ (B 0).support := (axis_support 0).symm ▸ h
  rw [agree_one p h,(B 0).off_support hn,top_inf_eq]

theorem analytic : A.AnalyticSubset (axis 0 ∪ axis 1) := by
  rw [← support]
  exact DefiningIdeal.analytic_support A J coherent.1

end Node

end ANNS.ChapterIII.ComplexGeometry
