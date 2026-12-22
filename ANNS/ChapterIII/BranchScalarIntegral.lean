module

public import ANNS.ChapterIII.CurvePullClass

/-! # ANNS III.2.142, (198)–(199). Using the same scalar form on all branches -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

namespace Branch

open HolBundle Picard.Curve
variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X}

variable (B : Branch A.object) (L : HolBundle.Object A 1)

open Presentation MeasureTheory CurveMass

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness ChernProduct

def scalarCurvature (g : L.data.Metric) : (line B.atlas).ClosedReal ⊤ 2 :=
  (line A).pullCycle (F:=B.baseMap) (line B.atlas) B.holomorphic ⊤ 2 (cycle ⟨L,g⟩)

variable [MeasurableSpace B.Y] [BorelSpace B.Y] (G : Fundamental.Metric B.pure)

theorem scalar_integral (g : L.data.Metric) :
    Hodge.integral G ((line B.atlas).asBase (B.scalarCurvature L g).val) =
      (B.degree (Line.cl L) : ℂ) := by
  let _ : LocallyCompactSpace X := remark_2_30 (example_2_31_i A.manifold)
  let Q := (B.pulled L).data
  let u : Q.ClosedReal ⊤ 2 :=
    L.data.pullCycle (F:=B.baseMap) Q B.holomorphic ⊤ 2 (g.chernCocycle ⊤)
  have he := CurveMass.square (F:=B.baseMap) Q B.holomorphic (g.chernCocycle ⊤)
  have ht := integral_as_base G u
  have hm := (Trace.manifold G).evalTwo_congr (unitForm B.atlas) unit_closed
    (B.scalarCurvature L g) (Q.pullCycle (F:=𝟙 B.Y) (line B.atlas)
      (Atlas.identity B.atlas) ⊤ 2 u) he
  have hu : CurrentDR.Pairing.wedge ((line B.atlas).asBase (B.scalarCurvature L g).val)
      (ChernProduct.unitForm B.atlas) = (line B.atlas).asBase (B.scalarCurvature L g).val :=
    forms_ext fun a => mul_one (CurrentDR.Pairing.read a
      ((line B.atlas).asBase (B.scalarCurvature L g).val))
  rw [← hu]
  exact hm.trans (ht.symm.trans (B.pulled_integral L G g))


end Branch

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection