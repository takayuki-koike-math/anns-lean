module

public import ANNS.ChapterIII.CanonicalChartMetric

/-! # ANNS v1.2 p.516. The Poincaré canonical metric in the original atlas -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 640000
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


/-- No change of the atlas in the type of the resulting line bundle. -/
def canonicalMetric : (canonical a).data.Metric :=
  CanonicalCoordinates.metric a (pure hp u) (equivalent hp u) (positiveDual hp u)

def diskFrame (i : X) : (canonical a).data.Display :=
  CanonicalCoordinates.display a (CanonicalCoordinates.admitted (pure hp u) (equivalent hp u) i)

theorem positive_original : (canonicalMetric a hp u).IsPositive :=
  CanonicalCoordinates.positive a (pure hp u) (equivalent hp u) _ (canonical_positive hp u)

variable (i : X) {z : H 1}

theorem length_original (hz : z ∈ ((pure hp u).coord i).target) :
    (canonicalMetric a hp u).lengthSq (diskFrame a hp u i) (((pure hp u).coord i).symm z) =
      (1 - ‖z 0‖^2)^2 / 2 :=
  (CanonicalCoordinates.length a (pure hp u) (equivalent hp u) (positiveDual hp u) i
    (((pure hp u).coord i).map_target hz)).trans (canonical_length hp u i hz)

theorem curvature_original (hz : z ∈ ((pure hp u).coord i).target) :
    evaluate (diskFrame a hp u i).domain z
        (Complex.I • (canonicalMetric a hp u).lineTheta (diskFrame a hp u i)) =
      omegaCoeff (-1) 2 z :=
  (CanonicalCoordinates.curvature_eq a (pure hp u) (equivalent hp u)
    (positiveDual hp u) i z).trans (canonical_curvature hp u i hz)

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
