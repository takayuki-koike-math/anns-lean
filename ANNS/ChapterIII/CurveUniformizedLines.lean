module

public import ANNS.ChapterIII.CurveUniformizedTypes

/-! # ANNS v1.2 pp.516–517, III.2.177–178. The reference line and metric on the original surface -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveUniformization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open WeierstrassPlane
open ANNS.ChapterIII.FiberExpansion
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}

open Atlas Tangent CurveReference CurveIntegration
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)


/-- The reference line, with its original transition functions in each case. -/
def reference (w : Model A) : HolBundle.Object A 1 := by
  cases w with
  | sphere s => exact sphereLine s
  | torus P _ u => exact ellipticLine P u
  | hyperbolic _ _ => exact canonical b

/-- The two pulled back Fubini–Study metrics and the dual of the
descended Poincaré metric, on the original atlas of X. -/
def referenceMetric (w : Model A) : (reference b w).data.Metric := by
  cases w with
  | sphere s => exact sphereMetric s
  | torus P _ u => exact ellipticMetric P u
  | hyperbolic hp u => exact PoincareDescent.canonicalMetric b hp u

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] in
theorem sphere_metric (s : A.Biholo (standard 1)) :
    referenceMetric b (.sphere s) = sphereMetric s := rfl

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] in
theorem elliptic_metric (P : PeriodPair) (hP : Marked P) (u : A.Biholo (torusAtlas P)) :
    referenceMetric b (.torus P hP u) = ellipticMetric P u := rfl

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] in
theorem disk_metric [SimplyConnectedSpace Y] {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) :
    referenceMetric b (.hyperbolic hp u) = PoincareDescent.canonicalMetric b hp u := rfl

theorem reference_positive (w : Model A) : (referenceMetric b w).IsPositive := by
  cases w with
  | sphere s => exact (sphere_reference b s).2
  | torus P _ u => exact (elliptic_reference b P u).2
  | hyperbolic hp u => exact PoincareDescent.positive_original b hp u

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
