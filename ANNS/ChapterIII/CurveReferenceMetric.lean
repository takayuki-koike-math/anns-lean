module

public import ANNS.ChapterIII.CurveReferenceProjectiveLine
public import ANNS.ChapterIII.KodairaPullMetric

/-! # ANNS v1.2 p.516. Pulling back the chosen reference metric -/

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


open KodairaEmbedding

def identity (P : HolBundle.Object A 1) : P.data.Iso P.data :=
  ⟨fun _ ↦ LinearEquiv.refl ℂ _,Atlas.identity _⟩

variable (e : A.Biholo B) (M : HolBundle.Object B 1)

def pullMetric (g : M.data.Metric) :
    (M.data.pullObject e.hol).data.Metric :=
  MetricTransfer.metric (M:=M) (immersion e) (identity _) g

theorem pullMetric_positive (g : M.data.Metric) (hg : g.IsPositive) :
    (pullMetric e M g).IsPositive :=
  MetricTransfer.positive (M:=M) (immersion e) (identity _) g hg

theorem pullMetric_weight (g : M.data.Metric) (u : M.data.Display) {x : X} (hx : e.e x ∈ u.base) :
    (pullMetric e M g).weight
        (MetricTransfer.pulled (M:=M) (immersion e) (identity (M.data.pullObject e.hol)) (u,x)) x =
      g.weight u (e.e x) :=
  MetricTransfer.weight (M:=M) (immersion e) (identity (M.data.pullObject e.hol)) g (u,x)
    ⟨A.mem x,hx⟩

attribute [local instance] sphere_countable sphere_connected
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (a : A.Pure 1)

abbrev sphereLine (s : A.Biholo (standard 1)) :=
  (dualLine 1).data.pullObject s.hol

def sphereMetric (s : A.Biholo (standard 1)) : (sphereLine s).data.Metric :=
  pullMetric s (dualLine 1) (QuotientLine.metric 1)

theorem sphere_reference (s : A.Biholo (standard 1)) :
    algebraicDegree a (Line.cl (sphereLine s)) = 1 ∧ (sphereMetric s).IsPositive :=
  ⟨(degree_pull a (pureStd 1) s (dualLine 1)).trans sphere_case.1,
    pullMetric_positive s _ _ sphere_case.2⟩

end ANNS.ChapterIII.ComplexGeometry.CurveReference
