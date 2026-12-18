module

public import ANNS.ChapterIII.RegularLocus
public import ANNS.ChapterIII.DoublePointExample
public import ANNS.ChapterIII.NodeSmoothLocus

/-! # ANNS III.2.38. All powers of the point ideal reduce to the simple point, but the node stays singular -/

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

namespace Reduction

open DefiningIdeal

open Atlas Atlas.DoublePoint

theorem thick_radical (k : ℕ) : radical (power k) = power 0 := by
  rw [← nullstellensatz (example_2_31_i line.manifold) (power k) (coherent k).1,
    DoublePoint.support,atlas_vanishing,simple_eq]

def thick (k : ℕ) : object (power k).object ≅ (power 0).object :=
  chart (power k) ≪≫ eqToIso (congrArg DefiningIdeal.object (thick_radical k))

theorem thick_smooth (k : ℕ) : NonSingular (object (power k).object) :=
  simple_manifold.chart.ofIso (thick k).symm

def node : object Node.J.object ≅ Node.J.object := fixed Node.reduced

theorem node_singular :
    SingularAt (object Node.J.object) (node.inv.val.base Node.origin) := by
  rintro ⟨n,h⟩
  apply Node.singular
  exact ⟨n,h.ofIsoAt node
    (congrArg (fun f : Node.J.object ⟶ Node.J.object ↦ f.val.base Node.origin) node.inv_hom_id)⟩

theorem comparison :
    SingularAt (power 1).object (origin 1) ∧
    NonSingular (object (power 1).object) ∧ Nonempty (object (power 1).object ≅ (power 0).object) ∧
    Nonempty (object Node.J.object ≅ Node.J.object) ∧
    SingularAt (object Node.J.object) (node.inv.val.base Node.origin) :=
  ⟨DoublePoint.singular,thick_smooth 1,⟨thick 1⟩,⟨node⟩,node_singular⟩

end Reduction

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
