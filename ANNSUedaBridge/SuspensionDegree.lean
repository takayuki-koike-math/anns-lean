module

public import ANNSUeda.Suspension.NormalChern
public import ANNSUeda.Suspension.GeneratorBasis
public import ANNS.ChapterIII.SurfaceChernPairing

/-! # ANNS IV.7 and V.4.6. The actual degree of the suspension character. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200
open ANNS.ChapterIV.SmoothCurve


open ANNS.ChapterII ANNS.ChapterII.ContinuousAtlas
open ANNS.SimplicialStars ANNS.ChapterIII.SurfaceDegree
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve

namespace Data
variable (S : Data)

/-- The pairing of III.2.141 for either orientation of the elliptic curve.
The stronger statement `normal_chern` uses no triangulation. -/
theorem normal_degree {ι : Type} (T : Triangulation S.center ι) [LinearOrder T.Vertex]
    (o : Orientation T.openStar) :
    sheafDegree T o (chern (X := TopCat.of S.center) S.normalCoordinates) = 0 := by
  rw [S.normal_chern,map_zero]

/-- The geometric data, marking and dual normal frame for a unitary germ.
The retraction and its section are holomorphic by `down_hol` and `zero_hol`. -/
theorem suspension_data (hu : ‖S.μ‖ = 1) :
    Smooth S.center ∧ IsCompact S.center ∧ IsConnected S.center ∧
    LeftInverse S.down S.zeroSection ∧ (∀ x ∈ S.center, S.leaf x = S.center) ∧
    S.Holonomy S.first id ∧ S.Holonomy S.second S.f ∧
    Unitary S.smooth S.compact ∧
    chern (X := TopCat.of S.center) S.normalCoordinates = 0 :=
  ⟨S.smooth,S.compact,S.connected,S.down_zero,fun _ hx => S.center_leaf hx,
    S.holonomy_first,S.holonomy_second,S.unitary hu,S.normal_chern⟩

end Data

end
end ANNS.ChapterIV.Suspension
