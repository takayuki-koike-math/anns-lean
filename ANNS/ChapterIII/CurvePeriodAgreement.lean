module

public import ANNS.ChapterIII.CurveIntegralClass
public import ANNS.ChapterIII.CurveOrientedCount

/-! # ANNS III.2.141, (196)–(197). The de Rham period and the oriented real integral in (196) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry Integration.Source Integration.Restriction Atlas.Paired
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext

open Picard Picard.Curve CurveIndex
open ANNS.SimplicialStars ANNS.ChapterIII.SurfaceDegree

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [ConnectedSpace X] [SecondCountableTopology X]
    {b : A.Pure 1} (G : Fundamental.Metric b)
    {ι : Type} (T : Triangulation X ι) [LinearOrder T.Vertex]
    (o : Orientation T.openStar) (h : IsComplexSpace A.object)
    (L : HolBundle.Object A 1) (g : L.data.Metric)

theorem formula_196_integral :
    Hodge.integral G (L.data.asBase (g.chernReal ⊤)) =
      (realIntegral T (complexSign T o h) L (g.realClass ⊤) : ℂ) := by
  rw [formula_196 T _ h,oriented_degree T o h b,Complex.ofReal_intCast,integral_chern G]

attribute [local instance] CurveIndex.carrierCompact

theorem formula_197_integral (D : Weil.Divisor A.object)
    (d : (divisorBundle D).data.Metric) :
    Hodge.integral G ((divisorBundle D).data.asBase (d.chernReal ⊤)) =
      ((∑ P ∈ points D,D.val P : ℤ) : ℂ) := by
  rw [integral_chern G,← lineOf_bundle,CurveIndex.divisor_value]


end ANNS.ChapterIII.ComplexGeometry.CurveMass