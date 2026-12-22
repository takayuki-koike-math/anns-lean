module

public import ANNS.ChapterIII.CurveUniformizedNumbers
public import ANNS.ChapterIII.CurveKodairaSystems

/-! # ANNS v1.2 pp.516–517, III.2.177–178. Reference metrics, their Chern integrals and local formulas -/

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

open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry.Potentials.FlatLines


theorem reference_integral [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b)
    (w : Model A) :
    Hodge.integral G ((reference b w).data.asBase ((referenceMetric b w).chernReal ⊤)) =
      (number (genus A) : ℂ) := by
  rw [chern_degree (reference b w) G (referenceMetric b w),reference_degree,Int.cast_natCast]

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] in
theorem spherical_form (s : A.Biholo (standard 1)) (L : HolBundle.Object A 1) :
    reframe (reference b (.sphere s)) L ((referenceMetric b (.sphere s)).chernReal ⊤) =
      fs L (CurveReference.immersion s) :=
  sphere_chern L s

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] in
theorem elliptic_form (P : PeriodPair) (hP : Marked P) (u : A.Biholo (torusAtlas P))
    (L : HolBundle.Object A 1) :
    reframe (reference b (.torus P hP u)) L ((referenceMetric b (.torus P hP u)).chernReal ⊤) =
      fs L ((param_immersion P).comp (CurveReference.immersion u)) :=
  elliptic_chern L P u

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection FubiniStudy PoincareDescent

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] in
theorem hyperbolic_form [SimplyConnectedSpace Y] {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) (i : X) {z : H 1}
    (hz : z ∈ ((PoincareDescent.pure hp u).coord i).target) :
    realAt ((referenceMetric b (.hyperbolic hp u)).chernReal ⊤) (diskFrame b hp u i)
      (((PoincareDescent.pure hp u).coord i).symm z) =
        (2 * Real.pi)⁻¹ • omegaCoeff (-1) 2 z :=
  disk_chern_at b hp u i hz

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
