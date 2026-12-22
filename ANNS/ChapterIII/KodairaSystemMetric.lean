module

public import ANNS.ChapterIII.ChowKodairaCriterion

/-! # ANNS v1.2 pp.484, 511–512. The hyperplane metric in the sections determining the embedding -/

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
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ProjectiveAtlas ProjectiveMetric HolBundle HolBundle.Presentation
open AnalyticGeometry ProjectiveMetric.QuotientLine Bidegree
open HolBundle.Presentation.Hodge

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ}

variable {L : HolBundle.Object A 1} {σ : H (n+1) →ₗ[ℂ] Global L} {F : X → Space n}


namespace Realizes

variable (r : Realizes σ F)

def continuousMap : TopCat.of X ⟶ TopCat.of (Space n) :=
  (Atlas.morphism r.embedding.immersion.regular).val.base

theorem immersion : A.Immersion (standard n) r.continuousMap :=
  r.embedding.immersion

/-- The quotient by the kernel of evaluation gives the identification with L. -/
def evaluationIso :
    ((dualLine n).data.pullObject r.immersion.regular).data.Iso L.data :=
  (bySections_iff.mp r.sections).pullbackIso

def systemMetric : L.data.Metric :=
  MetricTransfer.metric (M:=dualLine n) (L:=L) r.immersion r.evaluationIso
    (QuotientLine.metric n)

theorem system_positive : r.systemMetric.IsPositive :=
  MetricTransfer.positive (M:=dualLine n) (L:=L) r.immersion r.evaluationIso
    (QuotientLine.metric n) (QuotientLine.isPositive n)

def pulledForm : L.data.RealForms ⊤ 2 :=
  (dualLine n).data.pullReal L.data (F:=r.continuousMap) r.immersion.regular
    ⊤ 2 ((QuotientLine.metric n).chernReal ⊤)

theorem system_chern : r.pulledForm = r.systemMetric.chernReal ⊤ :=
  MetricTransfer.pull_chern (X:=TopCat.of X) (Y:=TopCat.of (Space n)) (F:=r.continuousMap)
    (M:=dualLine n) (L:=L) r.immersion r.evaluationIso (QuotientLine.metric n)

theorem closed : L.data.realD ⊤ 2 r.pulledForm = 0 := by
  rw [r.system_chern]
  exact (r.systemMetric.chernCocycle ⊤).property

theorem curvature (a : L.data.Display) {x : X} (hx : x ∈ a.base) :
    r.systemMetric.iCurvature a x = (2 * (Real.pi : ℂ)) • realAt r.pulledForm a x := by
  rw [r.system_chern]
  exact r.systemMetric.iCurvature_eq a hx

theorem positive_at (a : L.data.Display) {x : X} (hx : x ∈ a.base) :
    Fundamental.Positive ((2 * (Real.pi : ℂ)) • realAt r.pulledForm a x) := by
  rw [← r.curvature a hx]
  exact r.system_positive a x hx

end Realizes

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding
