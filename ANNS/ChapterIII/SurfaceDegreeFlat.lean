module

public import ANNS.ChapterIII.SurfaceDegreeCurvature
public import ANNS.ChapterIII.ChernTransport
public import ANNS.ChapterIII.PicardUnitary
public import ANNS.ChapterIII.KahlerCurve

/-! # ANNS III.2.141. Degree zero and flat unitary structures on an arbitrary compact curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open HolBundle.Presentation.Dolbeault
open Picard.Torus (complexOnO realOnO towerOnO)
attribute [local instance] complexOnO realOnO towerOnO
variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X}

open ANNS.SimplicialStars ANNS.ChapterIII.SurfaceDegree
open ANNS.AlgebraicTopology (SingularCohomology)
variable {ι : Type} (T : Triangulation X ι) [LinearOrder T.Vertex]
    (o : Orientation T.openStar)
attribute [local instance] Triangulation.finite_vertices

variable [CompactSpace X] (h : IsComplexSpace A.object) (L : HolBundle.Object A 1)

theorem degree_of_unitary (u : L.data.IsUnitaryFlat) :
    degree T o h (Line.cl L) = 0 :=
  (degree_iff_real T o h L).mpr (ChernInvariance.zero u)

open Potentials.FlatLines (HasFlatStructure presentation_iff)
variable [SecondCountableTopology X]

theorem degree_of_flat (u : HasFlatStructure L) :
    degree T o h (Line.cl L) = 0 := by
  obtain ⟨E,e,v⟩ := (presentation_iff L).mp u
  rw [(Line.eq_iff L E).mpr ((HolBundle.isomorphic_iff _ _).mpr e)]
  exact degree_of_unitary T o h E v

variable {b : A.Pure 1} (g : Fundamental.Metric b)

include g in
theorem flat_iff :
    HasFlatStructure L ↔ degree T o h (Line.cl L) = 0 := by
  refine ⟨degree_of_flat T o h L,fun h₀ => ?_⟩
  rw [degree_line,AddEquiv.map_eq_zero_iff] at h₀
  exact Torus.unitary_bundle g g.kahler_curve h L h₀

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve