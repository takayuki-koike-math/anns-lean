module

public import ANNS.ChapterIII.CurveGenusObstruction
public import ANNS.ChapterIII.UniformKoebe

/-! # ANNS v1.2 p.517, III.2.178. All the covering types without invoking the degree of the canonical line -/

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


open ANNS.ChapterIII.Uniformization

include b in
theorem one_iff :
    genus A = 1 ↔ IsElliptic A := by
  refine ⟨fun hg ↦ ?_,one_of_elliptic b⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨_,hq,_,ha⟩ := plane_map b x hg
  exact isElliptic_of_plane hq ha

variable [SimplyConnectedSpace Y]

include b in
theorem disk_cover :
    1 < genus A ↔ Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) := by
  refine ⟨fun hg ↦ ?_,fun ⟨u⟩ ↦ disk_obstruction b hp u⟩
  let _ := covering_hausdorff hp
  let _ := cover_lindelof hp
  have hn : ¬CompactSpace Y := by
    intro hc
    have e := (compact_iff b hp).mpr hc
    omega
  exact (open_uniformization (Lift.pure A _ b) hn).resolve_left fun h ↦ by
    have e := (plane_cover b hp).mpr h
    omega

include b in
theorem classification :
    let B := Lift.atlas A hp.isLocalHomeomorph
    (genus A = 0 ↔ Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) ∧
      Nonempty (B.Biholo (ProjectiveAtlas.standard 1))) ∧
    (genus A = 1 ↔ IsElliptic A ∧ Nonempty (B.Biholo line)) ∧
    (1 < genus A ↔ Nonempty (B.Biholo diskAtlas)) :=
  ⟨⟨fun h ↦ ⟨(sphere_iff b).mp h,(sphere_cover b hp).mp h⟩,
      fun h ↦ (sphere_iff b).mpr h.1⟩,
   ⟨fun h ↦ ⟨(one_iff b).mp h,(plane_cover b hp).mp h⟩,
      fun h ↦ (one_iff b).mpr h.1⟩,
   disk_cover b hp⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
