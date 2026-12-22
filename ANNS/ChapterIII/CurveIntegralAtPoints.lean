module

public import ANNS.ChapterIII.CurveIntegralDegree
public import ANNS.ChapterIII.CurvePeriodFormula

/-! # ANNS III.2, (197), (219)–(220). Integrals with point orders and dimensions -/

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

open DivisorMetric CurveMass MeasureTheory

variable [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] (b : A.Pure 1)


variable [MeasurableSpace X] [BorelSpace X] {b} (G : Fundamental.Metric b)

theorem integral_point_sum (D : Weil.Divisor A.object)
    (d : (divisorBundle D).data.Metric) :
    Hodge.integral G ((divisorBundle D).data.asBase (d.chernReal ⊤)) =
      ((∑ x ∈ pointSupport A.manifold (A.pure_iff.mpr b) D,
        order A.manifold (A.pure_iff.mpr b) D x : ℤ) : ℂ) := by
  have e : Line.cl (divisorBundle D) = lineOf A.manifold D := (lineOf_bundle A D).symm
  rw [integral_chern G,e,CurveIndex.divisor_value]
  exact congrArg Int.cast (mass_sum A.manifold (A.pure_iff.mpr b) D)

theorem integral_riemann_roch (L : HolBundle.Object A 1) (d : L.data.Metric) :
    (hZero A.object (Line.cl L) : ℂ) - hZero A.object
      (@Sub.sub (Classes A.object) _ (canonicalClass b) (Line.cl L)) =
      Hodge.integral G (L.data.asBase (d.chernReal ⊤)) + 1 - (CurveIndex.genus A : ℂ) := by
  rw [integral_chern G]
  exact_mod_cast CurveIndex.riemann_roch b (Line.cl L)

theorem integral_canonical (L : HolBundle.Object A 1)
    (e : Line.cl L = canonicalClass b) (d : L.data.Metric) :
    Hodge.integral G (L.data.asBase (d.chernReal ⊤)) = 2 * (CurveIndex.genus A : ℂ) - 2 := by
  rw [integral_chern G,e,canonical_degree b]
  push_cast
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve
