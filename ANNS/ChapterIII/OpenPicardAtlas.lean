module

public import ANNS.ChapterIII.OpenPicard
public import ANNS.ChapterII.SingularEdgeSpaces
public import ANNS.ChapterIII.AtlasContractible

/-! # ANNS III.2, pp. 515 and 517–518. The same class in ordinary singular cohomology and in local frames. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard
open HolBundle
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [PreconnectedSpace X] [NoncompactSpace X] {M : Atlas X} (b : M.Pure 1)

include b in
theorem stein : SteinSpace M.object := by
  let _ : PreconnectedSpace M.object.space := inferInstanceAs (PreconnectedSpace X)
  let _ : NoncompactSpace M.object.space := inferInstanceAs (NoncompactSpace X)
  exact QConvexity.RealModel.surface_stein M.manifold
    ((pure_iff _).mp ((Atlas.pure_iff _).mpr b))

def atlasPicard (b : M.Pure 1) : Classes M.object ≃+ Hs (Z M.object) 2 :=
  steinPicard (example_2_31_i M.manifold) (stein b)

theorem atlasPicard_apply (L : Classes M.object) :
    atlasPicard b L = c1 (example_2_31_i M.manifold) L := rfl

theorem frame_class [ParacompactSpace X] (L : HolBundle.Object M 1) :
    atlasPicard b (Line.cl L) = HolBundle.Presentation.c1 (X:=TopCat.of X) L.data := by
  exact Picard.Manifold.c1_eq L (example_2_31_i M.manifold)

/-- On an open Riemann surface the integral class in ordinary singular cohomology
classifies the line bundle, with exactly the sign of (193). -/
def singular (b : M.Pure 1) :
    Classes M.object ≃+ ANNS.AlgebraicTopology.SingularCohomology (TopCat.of X) ℤ 2 :=
  letI := b.charted
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H 1) X
  (atlasPicard b).trans (SingularEdge.sheaf (X:=TopCat.of X) M.locally_contractible ℤ 2)

theorem singular_apply [ParacompactSpace X] (L : Classes M.object) :
    singular b L = SingularEdge.sheaf (X:=TopCat.of X) M.locally_contractible ℤ 2
      (c1 (example_2_31_i M.manifold) L) := rfl

theorem contractible_picard [ContractibleSpace X] (b : M.Pure 1) :
    Subsingleton (Classes M.object) := by
  let _ := b.charted
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H 1) X
  let _ : Subsingleton (Hs (Z M.object) 2) := SingularEdge.contractible_positive
    (X:=TopCat.of X) M.locally_contractible ℤ (by decide)
  exact (atlasPicard b).injective.subsingleton

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
