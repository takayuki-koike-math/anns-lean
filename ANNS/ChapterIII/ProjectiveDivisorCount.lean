module

public import ANNS.ChapterIII.ProjectivePointLine
public import ANNS.ChapterIII.ProjectiveLineClassification
public import ANNS.ChapterIII.ProjectiveConnected
public import ANNS.ChapterIII.CurveIndexFormula

/-! # ANNS III.2.141. Formula (197) on the projective line with the orientation fixed by the hyperplane -/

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

open CurveIndex LineDegree Principal
attribute [local instance] CurveIndex.carrierCompact

theorem projective_point :
    projectiveDegree (lineOf PointOnLine.manifold (single PointOnLine.pointPrime)) = 1 := by
  rw [← PointOnLine.weil_point]
  change projectiveDegree (Cartier.Twist.pic (Cartier.ofWeil PointOnLine.manifold
    (Cartier.toWeil PointOnLine.manifold PointOnLine.divisorP))) = _
  rw [Cartier.ofWeil_toWeil]
  have e : Cartier.Twist.pic PointOnLine.divisorP = Line.cl hyperplane :=
    (Descent.class_eq_iff _ _).mpr PointOnLine.dual_iso
  rw [e,projective_positive]

local instance : ConnectedSpace (Projectivization ℂ (ComplexTangent.H (1+1))) := ProjectiveAtlas.standard_connected 1
local instance : SecondCountableTopology (Projectivization ℂ (ComplexTangent.H (1+1))) :=
  ProjectiveAtlas.countable (E:=H (1+1))

theorem projective_comparison (L : PicOne) :
    projectiveDegree L = algebraicDegree (ProjectiveMetric.pureStd 1) L := by
  let p := lineOf PointOnLine.manifold (single PointOnLine.pointPrime)
  have e : L = projectiveDegree L • p := by
    apply projectiveDegree.injective
    rw [map_zsmul,show projectiveDegree p = 1 from projective_point,
      zsmul_eq_mul, Int.cast_id,mul_one]
  conv_rhs => rw [e,map_zsmul]
  have h : algebraicDegree (ProjectiveMetric.pureStd 1) p = 1 :=
    value_one (ProjectiveMetric.pureStd 1) PointOnLine.pointPrime
  rw [h,zsmul_eq_mul,Int.cast_id,mul_one]

theorem formula_197_projective (D : Weil.Divisor POne.object) :
    projectiveDegree (lineOf POne.manifold D) = ∑ P ∈ points D,D.val P := by
  rw [projective_comparison,divisor_value]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve