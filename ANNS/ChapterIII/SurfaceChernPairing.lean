module

public import ANNS.ChapterIII.CurveChernSurjection
public import ANNS.ChapterIII.SurfaceDegreeEquivalence
public import ANNS.ChapterII.ContinuousAtlasTriangulated
public import ANNS.ChapterI.IntegralTriangulatedCech
public import ANNS.ChapterIII.PicardFrameClass

/-! # ANNS III.2.141. Pairing integral H² with the fundamental cycle via the actual open stars -/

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

omit [T2Space X] in
def starEquiv : SingularCohomology X ℤ 2 ≃+ H₂ T.openStar :=
  (T.ordinaryAbelianCechEquiv ℤ 2).toAddEquiv

variable [CompactSpace X]

def topDegree : SingularCohomology X ℤ 2 ≃+ ℤ :=
  (starEquiv T).trans o.degreeEquiv

omit [T2Space X] in
theorem topDegree_eval (v : ANNS.ChapterIII.SurfaceDegree.Z T.openStar) :
    topDegree T o ((starEquiv T).symm (projection T.openStar v)) =
      ∑ t : Face T.openStar,o.sign t * value v.val t.a t.b t.c := by
  rw [topDegree,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  exact o.degree_eval v

def sheafDegree : Hs (GX (TopCat.of X) ℤ) 2 ≃+ ℤ :=
  (ContinuousAtlas.proposition_3_81_integer_two (X:=TopCat.of X) T).trans (topDegree T o)

variable (h : IsComplexSpace A.object) (b : A.Pure 1)

def degree : Classes A.object →+ ℤ :=
  (sheafDegree T o).toAddMonoidHom.comp (Picard.c1 h)

include b in
theorem proposition_2_141 : Surjective (degree T o h) :=
  (sheafDegree T o).surjective.comp (c1_surjective b h)

omit [T2Space X] in
theorem degree_zero (L : Classes A.object) :
    degree T o h L = 0 ↔ L ∈ Pic0 h :=
  (sheafDegree T o).map_eq_zero_iff

omit [T2Space X] in
theorem kernel : (degree T o h).ker = Pic0 h :=
  AddSubgroup.ext fun L => degree_zero T o h L

theorem degree_line (L : HolBundle.Object A 1) :
    degree T o h (Line.cl L) =
      sheafDegree T o (HolBundle.Presentation.c1 (X:=TopCat.of X) L.data) :=
  congrArg (sheafDegree T o) (Picard.Manifold.c1_eq L h)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve