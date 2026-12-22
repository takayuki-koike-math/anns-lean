module

public import ANNS.ChapterIII.PoincareCanonicalCurvature

/-! # ANNS v1.2 p.516. Positivity of the canonical bundle in uniformizing coordinates -/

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

open ANNS.ChapterIII.Uniformization (unit inside center flip flip_zero flip_self flip_flip
  flip_mem flip_analytic denominator)

open ComplexTangent Atlas Tangent FubiniStudy
open Hypersurface (plane)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

open HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder
variable [ConnectedSpace X]


def positiveDual : (canonical (pure hp u)).data.Metric :=
  dualMetric (pure hp u) (descended hp u)

variable (i : X) {z : H 1}

theorem canonical_length (hz : z ∈ ((pure hp u).coord i).target) :
    (positiveDual hp u).lengthSq (dz (pure hp u) i) (((pure hp u).coord i).symm z) =
      (1 - ‖z 0‖^2)^2 / 2 := by
  unfold positiveDual
  rw [dual_length _ _ (((pure hp u).coord i).map_target hz),local_length hp u i hz,inv_div]

theorem canonical_curvature (hz : z ∈ ((pure hp u).coord i).target) :
    evaluate (dz (pure hp u) i).domain z
        (Complex.I • (positiveDual hp u).lineTheta (dz (pure hp u) i)) =
      omegaCoeff (-1) 2 z := by
  refine (dual_curvature (pure hp u) (descended hp u) i z).trans ?_
  change -(cover hp u).curvatureAt i z = _
  rw [curvature hp u i hz,neg_neg]

theorem canonical_positive : (positiveDual hp u).IsPositive := by
  apply Metric.positive_of_cover
  intro x
  let b := pure hp u
  refine ⟨dz b x,(dz_base _ _ _).mpr (b.mem x),?_⟩
  unfold Metric.iCurvature
  rw [show positiveDual hp u = dualMetric b (descended hp u) from rfl,dual_curvature]
  exact negative hp u x ((b.coord x).map_source (b.mem x))

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
