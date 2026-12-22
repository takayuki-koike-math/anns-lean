module

public import ANNS.ChapterIII.PointIntrinsicMass
public import ANNS.ChapterIII.CurveIndexFormula

/-! # ANNS III.2.142, (198)–(199). From point masses to the integral of the curvature of an arbitrary bundle -/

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
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry AnalyticGeometry.Principal Integration.Source
variable [T2Space X] [SecondCountableTopology X]
    (b : A.Pure 1) (D : Weil.Divisor A.object)
open CurveIndex DivisorMetric.CompactSupport
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext
variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {b} (G : Fundamental.Metric b)

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem compact_support : IsCompact (Weil.support D) := by
  let _ := carrierCompact A
  exact (Weil.support_closed D).isCompact

def divisorFactor (b : A.Pure 1) (D : Weil.Divisor A.object) : Factor A :=
  ⟨divisorBundle D,(adapted_exists D b (compact_support D)).choose⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem line_divisor (b : A.Pure 1) : Line.cl (divisorFactor b D).obj = lineOf A.manifold D :=
  (lineOf_bundle A D).symm

def value (t : ChernProduct.Trace A) (b : A.Pure 1) :
    Weil.Divisor A.object →+ ℂ :=
  AddMonoidHom.mk' (fun D => t.number [divisorFactor b D]) (by
    intro D E
    apply t.head_add
    apply ChernProduct.cl_add (example_2_31_i A.manifold)
    rw [line_divisor,line_divisor,line_divisor,map_add])

theorem point_number (P : Weil.Component A.object) :
    value (Trace.manifold G) b (single P) = 1 := by
  let D := single P
  let h := (divisorFactor b D).metric
  have ha : CompactSupport.Adapted D h := (adapted_exists D b (compact_support D)).choose_spec
  exact (integral_common G ha (unit_closed (A:=A))).symm.trans
    (mass_one b P ha.intrinsic_support)

attribute [local instance] carrierCompact

theorem divisor_number :
    value (Trace.manifold G) b D = ((∑ P ∈ points D,D.val P : ℤ) : ℂ) := by
  conv_lhs => rw [decomposition D (Weil.support_closed D).isCompact]
  rw [map_sum,Int.cast_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_zsmul,point_number,zsmul_eq_mul,mul_one]

variable [ConnectedSpace X]

theorem trace_degree (u : Factor A) :
    (Trace.manifold G).number [u] = (algebraicDegree b (Line.cl u.obj) : ℂ) := by
  obtain ⟨D,hD⟩ := onto_divisors b (Line.cl u.obj)
  rw [← hD,CurveIndex.divisor_value,← divisor_number D G]
  apply (Trace.manifold G).head_congr []
  apply ChernProduct.cl_congr (example_2_31_i A.manifold)
  rw [line_divisor,hD]

/-- Chern-Weil integral (196), evaluated by actual real-coordinate integration. -/
theorem integral_degree (L : HolBundle.Object A 1) (g : L.data.Metric) :
    Hodge.integral G (ChernProduct.curvature g) = (algebraicDegree b (Line.cl L) : ℂ) := by
  have h : product [⟨L,g⟩] = ChernProduct.curvature g := by
    apply forms_ext
    intro a
    exact mul_one (Pairing.read a (ChernProduct.curvature g))
  rw [← h]
  exact trace_degree G ⟨L,g⟩


end ANNS.ChapterIII.ComplexGeometry.CurveMass