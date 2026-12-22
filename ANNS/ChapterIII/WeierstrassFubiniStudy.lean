module

public import ANNS.ChapterIII.WeierstrassDegreeThree

/-! # ANNS v1.2 p.516. The restricted Fubini–Study metric -/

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
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

open KodairaEmbedding

def identityLine : (hyperplane L).data.Iso (hyperplane L).data :=
  ⟨fun _ ↦ LinearEquiv.refl ℂ _, Atlas.identity _⟩

/-- The restriction of the dual tautological metric via the given immersion. -/
def restrictedFS : (hyperplane L).data.Metric :=
  MetricTransfer.metric (M := dualLine 2) (param_immersion L) (identityLine L)
    (QuotientLine.metric 2)

theorem restrictedFS_positive : (restrictedFS L).IsPositive :=
  MetricTransfer.positive (M := dualLine 2) (param_immersion L) (identityLine L)
    (QuotientLine.metric 2) (mini_2_26 2).2.2

def frameFS (i : Fin 3) (p : Torus L) : (hyperplane L).data.Display :=
  MetricTransfer.pulled (M := dualLine 2) (param_immersion L) (identityLine L)
    (QuotientLine.display i,p)

theorem restrictedFS_weight (i : Fin 3) {p : Torus L} (hp : p ∈ patchAt L i) :
    (restrictedFS L).weight (frameFS L i p) p =
      FubiniStudy.potential 1 (ratios (pivot (n:=2) i) (parametrization L p)) := by
  have h := MetricTransfer.weight (M := dualLine 2) (param_immersion L) (identityLine L)
    (QuotientLine.metric 2) (x:=p) (QuotientLine.display i,p)
    (show p ∈ (frameFS L i p).base from ⟨(torusAtlas L).mem p,hp⟩)
  refine h.trans ?_
  have e := QuotientLine.weight (n:=2) i (ratios (pivot i) (parametrization L p))
  rw [point_ratios (pivot i) hp.1] at e
  exact e

def tripleFS : (tripleLine L).data.Metric :=
  MetricTransfer.metric (M := dualLine 2) (param_immersion L) (identify L)
    (QuotientLine.metric 2)

theorem tripleFS_positive : (tripleFS L).IsPositive :=
  MetricTransfer.positive (M := dualLine 2) (param_immersion L) (identify L)
    (QuotientLine.metric 2) (mini_2_26 2).2.2

/-- The elliptic part of the proof on p.516. Here 0 denotes the image of the lattice. -/
theorem elliptic_case :
    (torusAtlas L).ProperEmbedding (standard 2) (parametrization L) ∧
      range (parametrization L) = cubic L ∧
      Realizes (tripleSystem L) (parametrization L) ∧
      Isomorphic (tripleLine L) (hyperplane L) ∧
      algebraicDegree (curvePure L) (Line.cl (hyperplane L)) = 3 ∧
      (restrictedFS L).IsPositive :=
  ⟨param_embedding L,param_image L,realizes_triple L,triple_iso L,
    degree_three L,restrictedFS_positive L⟩

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
