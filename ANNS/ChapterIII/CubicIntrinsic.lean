module

public import ANNS.ChapterIII.CubicCrossing
public import ANNS.ChapterIII.TwoBranchesClosed

/-! # ANNS III.2.47. Exactly two intrinsic branches, singularity and pure dimension one -/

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

open AnalyticGeometry AnalyticGeometry.Branches

theorem two : Two (localBranch 1) (localBranch (-1)) :=
  Two.of_trace J origin (branch 1) (branch (-1)) (space 2) curve_space
    (branch_irreducible 1) (branch_irreducible (-1))
    (fun h ↦ (show (1:ℂ) ≠ -1 by norm_num) (germ_le h))
    (fun h ↦ (show (-1:ℂ) ≠ 1 by norm_num) (germ_le h)) branch_cover

theorem exact_branches : components curve_space (analytic_top curve_space origin) =
    {localBranch 1,localBranch (-1)} := two.exact_pair curve_space

theorem two_branches : (components curve_space (analytic_top curve_space origin)).card = 2 :=
  two.card curve_space

theorem all_dimension {Z : SetGerm J.object origin} (hz : Component J.object origin ⊤ Z) :
    Dimension.ofGerm J.object origin Z = 1 := by
  rcases (two.iff_component curve_space).mp hz with rfl|rfl
  · exact localDimension (.inl rfl)
  exact localDimension (.inr rfl)

theorem dimension_origin : Dimension.localDim J.object origin = 1 := by
  rw [two.dimension curve_space,localDimension (.inl rfl),localDimension (.inr rfl),max_self]

theorem pure : Dimension.Pure J.object 1 := by
  refine ⟨⟨origin⟩,fun p ↦ ?_⟩
  rw [Nat.cast_one,← dimension_origin,Dimension.closed_germ,Dimension.closed_germ]
  exact irreducible.constant (space 2) analytic_curve (support.le p.property) node_mem

theorem singular : SingularAt J.object origin := two.singular curve_space

theorem reducible : ¬ IrreducibleAt J.object origin := two.reducible

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
