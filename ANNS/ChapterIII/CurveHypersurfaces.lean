module

public import ANNS.ChapterIII.PureCodimension
public import ANNS.ChapterIII.CurveExamples
public import ANNS.ChapterIII.NodeVanishing

/-! # ANNS III.2.51. Examples of singular hypersurfaces and invariance under thickening -/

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

namespace Codimension

open Dimension
open scoped ENat

theorem pure_one (h : IsComplexManifold R) (hn : PureDim R 2)
    (J : DefiningIdeal R) (hj : LocallyFinitelyGenerated J.asModule) (hd : Pure J.object 1) :
    Hypersurface R J.support :=
  ⟨h,analytic_support J hj,of_pure (example_2_31_i h) hn J hj hd⟩

theorem crossing : Hypersurface Node.A.object (Node.axis 0 ∪ Node.axis 1) := by
  rw [← Node.support]
  exact pure_one Node.A.manifold (Node.A.pure_iff.mpr (Atlas.plain_pure 2))
    Node.J Node.coherent.1 node_pure

theorem thick_line (k : ℕ) : Hypersurface Node.A.object (ThickLine.power k).support :=
  pure_one Node.A.manifold (Node.A.pure_iff.mpr (Atlas.plain_pure 2))
    (ThickLine.power k) (ThickLine.coherent k).1 (ThickLine.pure k)

theorem cubic : Hypersurface (ProjectiveAtlas.standard 2).object NodalCubic.curve := by
  rw [← NodalCubic.support]
  exact pure_one (NodalCubic.manifold 2) (ProjectiveAtlas.standard_manifold 2).2.1 NodalCubic.J
    (theorem_2_163 (NodalCubic.space 2) NodalCubic.analytic_curve).1 NodalCubic.pure

theorem singular_hypersurface :
    Hypersurface Node.A.object (Node.axis 0 ∪ Node.axis 1) ∧
    vanishing Node.A.object (Node.axis 0 ∪ Node.axis 1) = Node.J ∧
    SingularAt Node.J.object Node.origin :=
  ⟨crossing,(atlas_vanishing _ _).trans Node.vanishing.symm,Node.singular⟩

end Codimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
