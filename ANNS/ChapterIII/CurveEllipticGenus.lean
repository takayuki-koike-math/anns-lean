module

public import ANNS.ChapterIII.CurveTorusIdentification
public import ANNS.ChapterI.SingularHomeomorphCohomology

/-! # ANNS III.2.178. The genus of the elliptic model and its topological invariance -/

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

open DeRham ANNS.AlgebraicTopology
open scoped ContinuousMap

open TranslationCurve ANNS.ChapterIII.FiberExpansion


include b in
omit [SecondCountableTopology X] [ConnectedSpace X] in
theorem genus_homeomorph {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {B : Atlas Y} (c : B.Pure 1) (e : X ≃ₜ Y) : genus A = genus B := by
  let g := Tangent.Hermitian.choose b
  let k := Tangent.Hermitian.choose c
  have he : singularBetti Y 1 = singularBetti X 1 := (singularHomeomorphEquiv ℂ e 1).finrank_eq
  have h : singularBetti X 1 = 2 * genus A := b_one g g.kahler_curve
  have a : singularBetti Y 1 = 2 * genus B := b_one k k.kahler_curve
  omega

theorem elliptic_genus (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    let _ := Elliptic.connected L
    let _ := Elliptic.compact L
    genus (Elliptic.model L) = 1 := by
  let _ := Elliptic.connected L
  let _ := Elliptic.compact L
  exact (genus_one_iff_canonical (Elliptic.curveDim L)).mpr (Elliptic.curveCanonical L)

include b in
omit [SecondCountableTopology X] [ConnectedSpace X] in
theorem genus_one_of_elliptic (h : IsElliptic A) : genus A = 1 := by
  obtain ⟨Λ,d,l,⟨e⟩⟩ := h
  let _ := Elliptic.compact Λ
  rw [genus_homeomorph b (Elliptic.curveDim Λ) e.toHomeomorph.symm]
  exact elliptic_genus Λ

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
