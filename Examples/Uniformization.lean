import ANNS.ChapterIII.Uniformization

open ANNS.ChapterIII ComplexGeometry ComplexGeometry.Atlas ComplexGeometry.Tangent
open TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [SecondCountableTopology X] {A : Atlas X} (b : A.Pure 1)

include b in
example [SimplyConnectedSpace X] :
    Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) ∨
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo diskAtlas) :=
  Uniformization.theorem_2_176 b

include b in
example [SimplyConnectedSpace X] (hn : ¬CompactSpace X) :
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo diskAtlas) :=
  Uniformization.open_uniformization b hn

include b in
example [CompactSpace X] [ConnectedSpace X] {p : Y → X} (hp : IsCoveringMap p)
    [SimplyConnectedSpace Y] :
    1 < AnalyticGeometry.CurveIndex.genus A ↔
      Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) :=
  Uniformization.lemma_2_178_disk b hp

#print axioms ANNS.ChapterIII.Uniformization.theorem_2_176
#print axioms ANNS.ChapterIII.Uniformization.open_uniformization
#print axioms ANNS.ChapterIII.Uniformization.lemma_2_178_disk
#print axioms ANNS.ChapterIII.Uniformization.Surface.Dipole.univalent
