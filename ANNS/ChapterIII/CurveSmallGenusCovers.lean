module

public import ANNS.ChapterIII.CurveSphereLinearSystem
public import ANNS.ChapterIII.CurveDiskClassification

/-! # ANNS v1.2 p.517, III.2.178. Compact, spherical and planar universal covers before formula (219) -/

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


include b in
theorem sphere_iff :
    genus A = 0 ↔ Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) := by
  refine ⟨sphere_of_zero b,?_⟩
  rintro ⟨s⟩
  let _ := simply_connected_of_projective_line s
  exact genus_zero_of_simply_connected b

include b hp in
theorem compact_iff [SimplyConnectedSpace Y] : genus A = 0 ↔ CompactSpace Y := by
  constructor
  · intro hg
    obtain ⟨e⟩ := sphere_of_zero b hg
    let _ := simply_connected_of_projective_line e
    obtain ⟨f,_⟩ := Lift.trivialize hp A
    exact f.toHomeomorph.symm.compactSpace
  intro h
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  let _ := Lift.finite_pi1 hp y
  exact genus_zero_of_finite b (p y)

include b in
theorem plane_map (x : X) (hg : genus A = 1) :
    ∃ (q : ℂ → X) (hq : IsCoveringMap q),
      q 0 = x ∧ Lift.LocalBiholo A hq.isLocalHomeomorph line := by
  obtain ⟨e⟩ := frame_of_genus_one b hg
  obtain ⟨S⟩ := TranslationCurve.uniform e
  exact ⟨S.orbit x,S.covering x,S.orbit_zero x,S.uniformize x⟩

theorem one_of_torus (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    let _ := Elliptic.connected Λ
    let _ := Elliptic.compact Λ
    genus (Elliptic.model Λ) = 1 := by
  let _ := Elliptic.connected Λ
  let _ := Elliptic.compact Λ
  have h : canonicalClass (Elliptic.curveDim Λ) = 0 := Elliptic.curveCanonical Λ
  rw [← hZero_canonical (Elliptic.curveDim Λ),h,hZero_trivial (Elliptic.curveDim Λ)]

include b in
omit [SecondCountableTopology X] [ConnectedSpace X] in
theorem one_of_elliptic (h : IsElliptic A) : genus A = 1 := by
  obtain ⟨Λ,d,l,⟨e⟩⟩ := h
  let _ := Elliptic.compact Λ
  rw [genus_homeomorph b (Elliptic.curveDim Λ) e.toHomeomorph.symm]
  exact one_of_torus Λ

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
