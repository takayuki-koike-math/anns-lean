module

public import ANNS.ChapterIII.ThickLine
public import ANNS.ChapterIII.PureReduction

/-! # ANNS III.2.49. Pure dimension of all thickenings of the line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

namespace ThickLine

open Node

theorem reduced_smooth (k : ℕ) : PureDim (Reduction.object (power k).object) 1 :=
  pull_dim (reduction k) (axis_pure 1)

theorem pure (k : ℕ) : Pure (power k).object 1 :=
  pure_of_smooth_reduction (R := (power k).object)
    ⟨⟨(0 : H 2),(support k).ge (show (0 : H 2) ∈ axis 1 from rfl)⟩⟩ (reduced_smooth k)

theorem reduced_manifold (k : ℕ) : IsComplexManifold (Reduction.object (power k).object) :=
  (manifold_iff_nonSingular (Reduction.complex (modelSpace k))).mpr
    (fun p ↦ ⟨1,reduced_smooth k p⟩)

end ThickLine

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
