module

public import ANNS.ChapterIII.CubicCoordinates
public import ANNS.ChapterIII.IrreducibleClosedSpace

/-! # ANNS III.2.47. Global irreducibility by taking the image of the projective line -/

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

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

open AnalyticGeometry AnalyticGeometry.Components

theorem manifold (n : ℕ) : IsComplexManifold (standard n).object :=
  (standard_manifold n).1

theorem space (n : ℕ) : IsComplexSpace (standard n).object :=
  example_2_31_i (manifold n)

theorem projective_irreducible (n : ℕ) :
    Branches.GloballyIrreducible (standard n).object := by
  rw [Dimension.irreducible_iff_connected (space n),manifold_regular (manifold n)]
  let : ConnectedSpace (standard n).object.space := standard_connected n
  exact isConnected_univ

theorem analytic_curve : AnalyticGeometry.AnalyticSubset (standard 2).object curve :=
  (atlas_iff _).mpr analytic

theorem irreducible : Components.Irreducible (standard 2).object curve := by
  rw [← range_nu]
  exact range_irreducible (Atlas.morphism nu_regular) (projective_irreducible 1)

abbrev J := vanishing (standard 2).object curve

theorem global_irreducible : Branches.GloballyIrreducible J.object :=
  (canonical_iff (space 2) analytic_curve).mpr irreducible

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
