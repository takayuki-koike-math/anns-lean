module

public import ANNS.ChapterIII.CurveSmallGenusCovers

/-! # ANNS v1.2 p.517, III.2.178. The genus obstruction for a disk cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open Descent CurveIndex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} (b : A.Pure 1)
attribute [local instance] CurveIndex.carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]

open Principal HolBundle HolBundle.Presentation KodairaEmbedding
open ANNS.Projective
open scoped LinearAlgebra.Projectivization

open Atlas TranslationCurve Tangent ANNS.ChapterIII.FiberExpansion
open ANNS.AlgebraicTopology
variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (hp : IsCoveringMap p)


variable [SimplyConnectedSpace Y]

include b in
theorem sphere_cover :
    genus A = 0 ↔
      Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo (ProjectiveAtlas.standard 1)) := by
  constructor
  · intro hg
    obtain ⟨s⟩ := sphere_of_zero b hg
    let _ := simply_connected_of_projective_line s
    obtain ⟨e,_⟩ := Lift.trivialize hp A
    exact ⟨e.trans s⟩
  rintro ⟨e⟩
  let _ := (ProjectiveAtlas.standard_manifold 1).2.2
  exact (compact_iff b hp).mpr e.toHomeomorph.symm.compactSpace

include b in
theorem plane_cover :
    genus A = 1 ↔ Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo line) := by
  constructor
  · intro hg
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨q,hq,h0,ha⟩ := plane_map b (p y) hg
    obtain ⟨e,_,_⟩ := cover_equiv hp hq (Lift.localBiholo A hp.isLocalHomeomorph) ha h0
    exact ⟨e⟩
  rintro ⟨u⟩
  exact one_of_elliptic b (isElliptic_of_plane
    (hp.comp_homeomorph u.symm.toHomeomorph) (change_source hp u.symm))

include b in
theorem disk_obstruction (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) :
    1 < genus A := by
  have h0 : genus A ≠ 0 := by
    intro he
    let _ := (compact_iff b hp).mp he
    exact disk_noncompact u.toHomeomorph.compactSpace
  have h1 : genus A ≠ 1 := by
    intro he
    obtain ⟨e⟩ := (plane_cover b hp).mp he
    exact disk_not_plane ⟨e.symm.trans u⟩
  omega

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
