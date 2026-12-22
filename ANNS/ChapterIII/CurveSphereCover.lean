module

public import ANNS.ChapterIII.CurveFiniteFundamentalGroup
public import ANNS.ChapterIII.CurveIntegralAtPoints

/-! # ANNS III.2.177. The genus-zero criterion with the universal covering projection -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

open ANNS.Projective
open scoped LinearAlgebra.Projectivization

variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (hp : IsCoveringMap p)

include b in
theorem cover_of_genus_zero [ConnectedSpace Y] (h : genus A = 0) :
    ∃ e : (Atlas.Lift.atlas A hp.isLocalHomeomorph).Biholo A,(e.e : Y → X) = p := by
  let _ := (genus_zero_iff_simply_connected b).mp h
  exact Atlas.Lift.trivialize hp A

include b hp in
theorem genus_zero_iff_compact_cover [SimplyConnectedSpace Y] :
    genus A = 0 ↔ CompactSpace Y := by
  constructor
  · intro h
    obtain ⟨e,_⟩ := cover_of_genus_zero b hp h
    exact e.toHomeomorph.symm.compactSpace
  intro h
  obtain ⟨o⟩ := (inferInstance : Nonempty Y)
  let _ := Atlas.Lift.finite_pi1 hp o
  exact genus_zero_of_finite b (p o)

include b in
theorem lemma_2_178_zero [SimplyConnectedSpace Y] :
    genus A = 0 ↔
      Nonempty ((Atlas.Lift.atlas A hp.isLocalHomeomorph).Biholo (ProjectiveAtlas.standard 1)) := by
  constructor
  · intro h
    obtain ⟨e,_⟩ := cover_of_genus_zero b hp h
    obtain ⟨f⟩ := projective_line_of_genus_zero b h
    exact ⟨e.trans f⟩
  rintro ⟨e⟩
  let _ := (ProjectiveAtlas.standard_manifold 1).2.2
  exact (genus_zero_iff_compact_cover b hp).mpr e.toHomeomorph.symm.compactSpace

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
