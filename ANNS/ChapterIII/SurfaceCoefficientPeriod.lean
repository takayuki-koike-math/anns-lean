module

public import ANNS.ChapterIII.SurfaceAbelianSum
public import ANNS.ChapterIII.SurfaceChernPairing
public import ANNS.ChapterII.ConvexGoodComparison
public import ANNS.ChapterIII.RealChernClass

/-! # ANNS III.2.141. Compatibility of the fundamental sum with the change of constants in II.3.81 -/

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

open ANNS.Integral.CechComplexCoefficients (Cohomology)
open ANNS.Integral.CechComplexCoefficients (coefficientCohomology)
variable {G : Type} [AddCommGroup G]

def starCoordinates (G : Type) [AddCommGroup G] :
    Hs (GX (TopCat.of X) G) 2 ≃+ Cohomology T.openStar G 2 :=
  (proposition_3_81_sheaf (X:=TopCat.of X) T G 2).trans
    (T.ordinaryAbelianCechEquiv G 2).toAddEquiv

omit [T2Space X] [LinearOrder T.Vertex] in
theorem change_constants (f : ℤ →ₗ[ℤ] G) (z : Hs (GX (TopCat.of X) ℤ) 2) :
    starCoordinates T G (Sheaf.H.map (coefficient (TopCat.of X) f) 2 z) =
      coefficientCohomology T.openStar f 2 (starCoordinates T ℤ z) := by
  rw [starCoordinates,starCoordinates,AddEquiv.trans_apply,AddEquiv.trans_apply,
    proposition_3_81_sheaf,proposition_3_81_sheaf,sheafToSingular_natural]
  exact ANNS.Integral.SmallSingular.goodOpenCoverOrdinaryCechEquiv_coefficient
    X T.openStar f T.isOpen_openStar T.openStar_cover T.tuple_intersection_contractible 2 _

variable [CompactSpace X]

def period (G : Type) [AddCommGroup G] : Hs (GX (TopCat.of X) G) 2 →+ G :=
  (o.integrate G).toAddMonoidHom.comp (starCoordinates T G).toAddMonoidHom

omit [T2Space X] in
theorem period_natural (f : ℤ →ₗ[ℤ] G) (z : Hs (GX (TopCat.of X) ℤ) 2) :
    period T o G (Sheaf.H.map (coefficient (TopCat.of X) f) 2 z) =
      f (sheafDegree T o z) := by
  change o.integrate G (starCoordinates T G _) = _
  rw [change_constants]
  exact o.integer_change f (starCoordinates T ℤ z)

omit [T2Space X] in
theorem period_real (z : Hs (GX (TopCat.of X) ℤ) 2) :
    period T o ℝ (Sheaf.H.map (integersReal (TopCat.of X)) 2 z) = (sheafDegree T o z : ℝ) :=
  period_natural T o (Int.castAddHom ℝ).toIntLinearMap z

omit [T2Space X] in
include o in
theorem change_injective : Injective (Sheaf.H.map (integersReal (TopCat.of X)) 2) := by
  intro v w h
  have he := congrArg (period T o ℝ) h
  rw [period_real,period_real,Int.cast_inj] at he
  exact (sheafDegree T o).injective he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve