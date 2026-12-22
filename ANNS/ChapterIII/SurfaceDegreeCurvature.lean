module

public import ANNS.ChapterIII.SurfaceCoefficientPeriod
public import ANNS.ChapterIII.ChernRepresentative

/-! # ANNS III.2.141. Formula (196) by the de Rham pairing and the integral fundamental cycle -/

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

open scoped ContinuousAtlas
variable [CompactSpace X] (h : IsComplexSpace A.object) (L : HolBundle.Object A 1)

/-- The period of a real de Rham class in the sense of I.8.41, evaluated on
the signed sum of all triangles, using II.3.81 on the open stars. -/
def realIntegral : L.data.DR ⊤ 2 →+ ℝ :=
  (period T o ℝ).comp (deRhamTwo (X:=TopCat.of X) L.data).toAddMonoidHom

theorem formula_196 (g : L.data.Metric) :
    realIntegral T o L (g.realClass ⊤) = (degree T o h (Line.cl L) : ℝ) := by
  rw [realIntegral,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    Metric.proposition_2_22,realC1,period_real,degree_line]

theorem metric_independent (g g' : L.data.Metric) :
    realIntegral T o L (g.realClass ⊤) = realIntegral T o L (g'.realClass ⊤) := by
  rw [realIntegral,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,Metric.proposition_2_22,Metric.proposition_2_22]

omit [T2Space X] in
theorem topological_iff (K M : Classes A.object) :
    degree T o h K = degree T o h M ↔ Picard.forget h K = Picard.forget h M :=
  (sheafDegree T o).injective.eq_iff.trans (Picard.c1_eq_iff h K M)

omit [T2Space X] in
theorem trivial_iff (K : Classes A.object) :
    degree T o h K = 0 ↔ Picard.forget h K = 0 :=
  (degree_zero T o h K).trans (Picard.mem_iff h K)

theorem degree_iff_real :
    degree T o h (Line.cl L) = 0 ↔ realC1 (X:=TopCat.of X) L.data = 0 := by
  rw [degree_line,AddEquiv.map_eq_zero_iff,realC1]
  constructor
  · intro hc
    rw [hc,map_zero]
  · intro hc
    exact (change_injective T o) (hc.trans (map_zero _).symm)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve