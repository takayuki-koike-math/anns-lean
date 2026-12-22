module

public import ANNS.ChapterIII.CurveReferenceMetric
public import ANNS.ChapterIII.WeierstrassFubiniStudy

/-! # ANNS v1.2 p.516. The two compact models in the proof -/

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


open WeierstrassPlane

attribute [local instance] compactTorus connectedTorus hausdorffTorus
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (a : A.Pure 1) (Λ : PeriodPair)

abbrev ellipticLine (u : A.Biholo (torusAtlas Λ)) :=
  (hyperplane Λ).data.pullObject u.hol

def ellipticMetric (u : A.Biholo (torusAtlas Λ)) : (ellipticLine Λ u).data.Metric :=
  pullMetric u (hyperplane Λ) (restrictedFS Λ)

theorem elliptic_reference (u : A.Biholo (torusAtlas Λ)) :
    algebraicDegree a (Line.cl (ellipticLine Λ u)) = 3 ∧ (ellipticMetric Λ u).IsPositive :=
  ⟨(degree_pull a (curvePure Λ) u (hyperplane Λ)).trans (degree_three Λ),
    pullMetric_positive u _ _ (restrictedFS_positive Λ)⟩

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]

theorem elliptic_embedding (u : A.Biholo (torusAtlas Λ)) :
    A.ProperEmbedding (standard 2) (parametrization Λ ∘ u.e) ∧
      range (parametrization Λ ∘ u.e) = cubic Λ := by
  have hi := (param_immersion Λ).comp (immersion u)
  have hc := hi.regular.continuous
  have he := (param_injective Λ).comp u.e.injective
  refine ⟨⟨⟨hi,(hc.isClosedEmbedding he).isEmbedding⟩,hc.isProperMap⟩,?_⟩
  rw [Set.range_comp,u.e.surjective.range_eq,image_univ,param_image]

theorem sphere_embedding (s : A.Biholo (standard 1)) :
    A.ProperEmbedding (standard 1) s.e :=
  ⟨⟨immersion s,s.toHomeomorph.isEmbedding⟩,s.hol.continuous.isProperMap⟩

end ANNS.ChapterIII.ComplexGeometry.CurveReference
