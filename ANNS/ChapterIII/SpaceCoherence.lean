module

public import ANNS.ChapterIII.QuotientRelations
public import ANNS.ChapterIII.QuotientPatch

/-! # ANNS III.2.36. The structure sheaf of every complex space is coherent -/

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

theorem DefiningIdeal.quotient_coherent (J : DefiningIdeal R)
    (hR : CoherentRing (structureSheaf R)) (h : LocallyFinitelyGenerated J.asModule) :
    CoherentRing (structureSheaf J.object) :=
  QuotientCoherence.quotient J hR h

theorem IsComplexSpace.coherent (h : IsComplexSpace R) : CoherentRing (structureSheaf R) := by
  apply Window.coherent_of_cover
  intro p
  let P := h.patch p
  exact ⟨P.ideal.object.space,inferInstance,structureSheaf P.ideal.object,
    P.i.val.base,P.immersion.base_open,⟨P.center,P.atCenter⟩,⟨openWindow P.i⟩,
    P.ideal.quotient_coherent (Atlas.domain P.domain).coherent P.coherent.1⟩

theorem proposition_2_36_i (h : IsComplexSpace R) : CoherentRing (structureSheaf R) :=
  h.coherent

end ANNS.ChapterIII.ComplexGeometry
