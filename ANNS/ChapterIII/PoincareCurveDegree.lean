module

public import ANNS.ChapterIII.PoincareOriginalCanonical
public import ANNS.ChapterIII.CurveDegreeComparison
public import ANNS.ChapterIII.CurveRiemannRochFormula

/-! # ANNS v1.2 p.516. The degree of the positive canonical metric on a compact disk quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ComplexTangent Atlas Tangent FubiniStudy HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder
open CanonicalCoordinates

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    [ConnectedSpace X] (a : A.Pure 1)
    {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.CurveIndex CurveIntegration
open HolBundle.Presentation.Hodge
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]


include hp u in
theorem canonical_degree_pos :
    0 < algebraicDegree a (Line.cl (canonical a)) :=
  (positive_iff_degree_by_curvature a (canonical a)).mp
    ⟨canonicalMetric a hp u,positive_original a hp u⟩

include a hp u in
theorem disk_genus : 1 < genus A := by
  have he : 0 < algebraicDegree a (canonicalClass a) := canonical_degree_pos a hp u
  rw [canonical_degree] at he
  omega

theorem disk_reference :
    algebraicDegree a (Line.cl (canonical a)) = 2 * (genus A : ℤ) - 2 ∧
      0 < 2 * (genus A : ℤ) - 2 ∧ (canonicalMetric a hp u).IsPositive := by
  have hg := disk_genus a hp u
  exact ⟨canonical_degree a,by omega,positive_original a hp u⟩

theorem disk_reference_nat :
    algebraicDegree a (Line.cl (canonical a)) = ((2 * genus A - 2 : ℕ) : ℤ) ∧
      0 < 2 * genus A - 2 ∧ (canonicalMetric a hp u).IsPositive := by
  obtain ⟨he,hg,hp'⟩ := disk_reference a hp u
  exact ⟨by omega,by omega,hp'⟩

theorem disk_integral [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric a) :
    Hodge.integral G ((canonical a).data.asBase ((canonicalMetric a hp u).chernReal ⊤)) =
      ((2 * (genus A : ℤ) - 2 : ℤ) : ℂ) :=
  (chern_degree (canonical a) G (canonicalMetric a hp u)).trans
    (congrArg (Int.cast (R:=ℂ)) (disk_reference a hp u).1)

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
