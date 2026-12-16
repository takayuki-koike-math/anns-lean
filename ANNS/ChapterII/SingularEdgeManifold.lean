module

public import ANNS.ChapterII.SingularEdgeOpen
public import ANNS.ChapterII.LocalDRFlat

/-! # ANNS II.3.81. Manifold neighborhoods supply the local hypothesis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

open scoped Topology

theorem strong_of_charted (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TopCat.{0}) [ChartedSpace E X] : StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    rw [Filter.hasBasis_self]
    intro s hs
    obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp hs
    obtain ⟨V,hv,hv',h⟩ := LocalDeRham.shrink E ⟨t,ho⟩ x hx
    exact ⟨V,V.isOpen.mem_nhds hv,h,fun _ h ↦ ht (hv' h)⟩

theorem lc_of_charted (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TopCat.{0}) [ChartedSpace E X] : LocallyContractibleSpace X :=
  let := strong_of_charted E X
  StronglyLocallyContractibleSpace.locallyContractible

theorem leray_charted (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : TopCat.{0}} [ChartedSpace E X] [MetrizableSpace X] {ι : Type} {U : ι → Opens X}
    (hu : iSup U = ⊤) (h : Good U) (G : Type) [AddCommGroup G] : Leray (GX X G) U :=
  leray (lc_of_charted E X) hu h G

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
