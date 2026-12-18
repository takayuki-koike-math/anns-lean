module

public import ANNS.ChapterIII.PureByBranches
public import ANNS.ChapterIII.TwoBranches
public import ANNS.ChapterIII.DimensionExamples

/-! # ANNS III.2.49. Formula (159) for the crossing -/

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

namespace NodeBranches

open Node Branches

open Dimension

theorem two : Two (line 0) (line 1) :=
  ⟨line_irreducible 0,line_irreducible 1,
    fun h ↦ zero_ne_one (line_le h),fun h ↦ one_ne_zero (line_le h),line_cover⟩

theorem dimension_line (i : Fin 2) : ofGerm J.object origin (line i) = 1 := by
  have he := (pure_iff_components space node_pure.1).mp node_pure origin (line i)
  rw [Nat.cast_one] at he
  exact he ((mem_components space (analytic_top space origin)).mp
    (by rw [exact_branches]; exact mem_axes.mpr ⟨i,rfl⟩))

theorem dimension_max : localDim J.object origin = max (1 : Value) 1 := by
  rw [two.dimension space,dimension_line,dimension_line]

theorem crossing_dimension :
    Reduced J.object ∧ Pure J.object 1 ∧ SingularAt J.object origin ∧
    part 0 ≠ 0 ∧ part 1 ≠ 0 ∧ part 0 * part 1 = 0 ∧
    (∀ i, ofGerm J.object origin (line i) = 1) ∧
    localDim J.object origin = max (1 : Value) 1 :=
  ⟨reduced,node_pure,singular,part_ne 0,part_ne 1,part_mul,dimension_line,dimension_max⟩

end NodeBranches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
