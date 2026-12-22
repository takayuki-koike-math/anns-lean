import ANNS.ChapterIII.CurveUniformizationCriterion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5700
open ANNS ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry AnalyticGeometry AnalyticGeometry.CurveIndex
open CurveTypes TranslationCurve Tangent Atlas Principal
open HolBundle KodairaEmbedding
open scoped Classical
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) (P : Weil.Component A.object) (L : Picard.Classes A.object)

include b in
example : hZero A.object L ≤ hZero A.object (L + lineOf A.manifold (single P)) :=
  add_point b L P

include b in
example (D : Weil.Divisor A.object) (hd : Weil.Effective D) :
    hZero A.object L ≤ hZero A.object (L + lineOf A.manifold D) :=
  monotone_of_effective b D hd L

include b in
example (D : Weil.Divisor A.object) (hd : Weil.Effective D) :
    1 ≤ hZero A.object (lineOf A.manifold D) := effective_section b D hd

example (hg : genus A = 1) : canonicalClass b = 0 := class_zero b hg

example : genus A = 1 ↔ Nonempty ((canonical b).data.Frame ⊤) := frame_criterion b

include b in
example (hg : genus A = 0) : hZero A.object (lineOf A.manifold (single P)) = 2 :=
  degree_one_sections b hg P

example (M : HolBundle.Object A 1) (hg : genus A = 0)
    (he : algebraicDegree b (Line.cl M) = 1) : VeryAmple M := one_very_ample b M hg he

include b in
example : genus A = 0 ↔ Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) := sphere_iff b

include b in
example : genus A = 1 ↔ IsElliptic A := one_iff b

variable {p : Y → X} (hp : IsCoveringMap p) [SimplyConnectedSpace Y]

include b hp in
example : genus A = 0 ↔ CompactSpace Y := compact_iff b hp

include b in
example : genus A = 0 ↔ Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo
    (ProjectiveAtlas.standard 1)) := sphere_cover b hp

include b in
example : genus A = 1 ↔ Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo line) :=
  plane_cover b hp

include b in
example : 1 < genus A ↔ Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) :=
  disk_cover b hp

include b in
example (h : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) : 1 < genus A :=
  (CurveTypes.classification b hp).2.2.mpr ⟨h⟩

end

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.section_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.subtract
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.add_point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.monotoneTwists
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.monotone_of_effective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.effective_section
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.effective_class
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.remove_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.canonical_split
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.no_canonical_split
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.class_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.frame_of_genus_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.frame_criterion
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.degree_one_sections
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.vanish_negative_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.vanish_two
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.one_very_ample
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.sphere_system
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.sphere_of_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.sphere_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.compact_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.plane_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.one_of_torus
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.one_of_elliptic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.sphere_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.plane_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.disk_obstruction
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.one_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.disk_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.classification
