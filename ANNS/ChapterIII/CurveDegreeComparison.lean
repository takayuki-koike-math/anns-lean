module

public import ANNS.ChapterIII.CurveIntegralPositivity
public import ANNS.ChapterIII.CurveCurvatureMass
public import ANNS.ChapterIII.SerreMetricExistence

/-! # ANNS v1.2, (196) and III.2.177. Integral comparison and degree zero

Use the point-mass computation for the integral of the scalar curvature.
This also removes all choices of auxiliary metrics and measures from
the degree-zero criterion. No triangulation or orientation is required.
-/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
open AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

variable {X : Type} [TopologicalSpace X] {A : Atlas X}

open Dolbeault Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    {b : A.Pure 1} (L : HolBundle.Object A 1)

section
variable [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b) (h : L.data.Metric)

/-- The integral from the global Dolbeault trace is the degree homomorphism. -/
theorem evaluate_degree :
    evaluate G (Flatness.curvature h) = (algebraicDegree b (Line.cl L) : ℂ) := by
  have e : scalar (Flatness.curvature h) = ChernProduct.curvature h :=
    ChernProduct.forms_ext fun a ↦ Flatness.curvature_coeff h a
  change Hodge.integral G (scalar _) = _
  rw [e]
  exact CurveMass.integral_degree G L h

theorem chern_degree :
    Hodge.integral G (L.data.asBase (h.chernReal ⊤)) =
      (algebraicDegree b (Line.cl L) : ℂ) :=
  (evaluate_curvature G L h).symm.trans (evaluate_degree L G h)

end

variable (b)

theorem unitary_iff_degree_zero :
    HasFlatStructure L ↔ algebraicDegree b (Line.cl L) = 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let G := Tangent.Hermitian.choose b
  let h := L.data.metric_exists.some
  rw [unitary_iff_integral_zero G L h,chern_degree L G h,Int.cast_eq_zero]

/-- The sign test via the directly corrected metric, before using any power of L. -/
theorem positive_iff_degree_by_curvature :
    (∃ g : L.data.Metric, g.IsPositive) ↔ 0 < algebraicDegree b (Line.cl L) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let G := Tangent.Hermitian.choose b
  let h := L.data.metric_exists.some
  rw [positive_iff_integral G L h,chern_degree L G h,Complex.intCast_re]
  exact Int.cast_pos (R := ℝ)

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
