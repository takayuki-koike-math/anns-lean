module

public import ANNS.ChapterIII.CurveReferencePullback
public import ANNS.ChapterIII.ProjectivePointLine
public import ANNS.ChapterIII.ProjectiveConnected
public import ANNS.ChapterIII.ProjectiveLineClassification
public import ANNS.ChapterIII.FubiniStudyMetric

/-! # ANNS v1.2 p.516. The degree on the sphere and the hyperplane generator -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveReference

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}


open Picard.Curve

theorem sphere_countable : SecondCountableTopology (Space 1) :=
  ProjectiveAtlas.countable (E:=H 2)

theorem sphere_connected : ConnectedSpace (Space 1) :=
  ProjectiveAtlas.standard_connected 1

attribute [local instance] sphere_countable sphere_connected

theorem hyperplane_point :
    Line.cl (dualLine 1) =
      lineOf PointOnLine.manifold (Principal.single PointOnLine.pointPrime) := by
  refine ((Line.eq_iff _ _).mpr PointOnLine.to_dual).symm.trans ?_
  rw [← PointOnLine.weil_point]
  change Line.cl (Cartier.Twist.bundle (standard 1) PointOnLine.divisorP) =
    Cartier.Twist.pic (Cartier.ofWeil PointOnLine.manifold
      (Cartier.toWeil PointOnLine.manifold PointOnLine.divisorP))
  rw [Cartier.ofWeil_toWeil,Cartier.Twist.bundle_class]

theorem hyperplane_degree :
    algebraicDegree (pureStd 1) (Line.cl (dualLine 1)) = 1 := by
  rw [hyperplane_point]
  exact value_one (pureStd 1) _

/-- The Picard classification in III.2.141 and the divisor degree use the same generator. -/
theorem sphere_degree (u : PicOne) :
    algebraicDegree (pureStd 1) u = projectiveDegree u := by
  have e : u = (projectiveDegree u) • Line.cl (dualLine 1) := by
    apply projectiveDegree.injective
    rw [map_zsmul]
    have he : projectiveDegree (Line.cl (dualLine 1)) = 1 := projective_positive
    rw [he,zsmul_eq_mul,Int.cast_id,mul_one]
  exact (congrArg (algebraicDegree (pureStd 1)) e).trans (by
    rw [map_zsmul,hyperplane_degree,zsmul_eq_mul,Int.cast_id,mul_one])

theorem sphere_twist (u : LineDegree.BundleOnLine) (m : ℤ) :
    algebraicDegree (pureStd 1) (Line.cl u) = m ↔ Isomorphic u (twisting m) := by
  rw [sphere_degree,degree_iff]

theorem sphere_case :
    algebraicDegree (pureStd 1) (Line.cl (dualLine 1)) = 1 ∧
      (QuotientLine.metric 1).IsPositive :=
  ⟨hyperplane_degree,(mini_2_26 1).2.2⟩

end ANNS.ChapterIII.ComplexGeometry.CurveReference
