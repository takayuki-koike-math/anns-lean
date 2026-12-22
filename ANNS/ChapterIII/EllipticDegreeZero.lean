module

public import ANNS.ChapterIII.EllipticDifferential
public import ANNS.ChapterIII.CurveGenusIndex
public import ANNS.ChapterIII.BundleGlobalFrame
public import ANNS.ChapterIII.LineBundleClasses

/-! # ANNS v1.2 p.517, III.2.178. Degree zero and genus one from the descended frame -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.EllipticDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1)


open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

theorem class_of_frame (e : (canonical b).data.Frame ⊤) : canonicalClass b = 0 :=
  (Line.trivial_iff _).mp ((Presentation.trivial_iff_frame _).mpr ⟨e⟩)

/-- Deduce both numerical conclusions directly from the specified frame. -/
theorem degree_of_frame [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ConnectedSpace X] (e : (canonical b).data.Frame ⊤) :
    algebraicDegree b (canonicalClass b) = 0 ∧ genus A = 1 := by
  have h := class_of_frame b e
  constructor
  · rw [h,map_zero]
  · rw [← hZero_canonical b,h,hZero_trivial b]

open FiberExpansion.Elliptic

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]

abbrev dzFrame : (canonical (curveDim Λ)).data.Frame ⊤ :=
  globalFrame (curveDim Λ) (coord Λ) (curveDim Λ).admitted (curveDim Λ).mem (translations Λ)

theorem class_trivial : canonicalClass (curveDim Λ) = 0 :=
  class_of_frame _ (dzFrame Λ)

variable [IsZLattice ℝ Λ]
attribute [local instance] FiberExpansion.Elliptic.connected FiberExpansion.Elliptic.compact

theorem degree_genus :
    algebraicDegree (curveDim Λ) (canonicalClass (curveDim Λ)) = 0 ∧
    genus (FiberExpansion.Elliptic.model Λ) = 1 :=
  degree_of_frame (curveDim Λ) (dzFrame Λ)

end ANNS.ChapterIII.ComplexGeometry.EllipticDifferential
