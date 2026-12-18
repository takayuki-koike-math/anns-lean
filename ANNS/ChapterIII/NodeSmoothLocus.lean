module

public import ANNS.ChapterIII.AxisAway
public import ANNS.ChapterIII.LocalComparisonIso

/-! # ANNS III.2.31(iii). Both punctured branches have local dimension one in the quotient structure -/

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

namespace Node

open Atlas


def branch_zero_iso :
    J.object.restrict (J.pre (off 1)) ≅ (B 0).object.restrict ((B 0).pre (off 1)) :=
  LocalComparison.iso J (B 0) (off 1) agree_zero

def branch_one_iso :
    J.object.restrict (J.pre (off 0)) ≅ (B 1).object.restrict ((B 1).pre (off 0)) :=
  LocalComparison.iso J (B 1) (off 0) agree_one

theorem away (p : J.base) (hp : p ≠ origin) : ModeledAt J.object p 1 := by
  rcases zero_or p.val with e|h|h
  · exact False.elim (hp (Subtype.ext e))
  · exact LocalComparison.modeled J (B 0) (off 1) agree_zero (axis_pure 0) p h
  exact LocalComparison.modeled J (B 1) (off 0) agree_one (axis_pure 1) p h

theorem singular_iff (p : J.base) : SingularAt J.object p ↔ p = origin := by
  constructor
  · exact fun h ↦ by_contra fun hn ↦ h ⟨1,away p hn⟩
  rintro rfl
  exact singular

theorem example_2_31_iii :
    IsComplexSpace J.object ∧ J.support = axis 0 ∪ axis 1 ∧
    J.atPoint (0 : H 2) = branch 0 ⊓ branch 1 ∧ (branch 0).IsPrime ∧ (branch 1).IsPrime ∧
    Reduced J.object ∧ part 0 ≠ 0 ∧ part 1 ≠ 0 ∧ part 0 * part 1 = 0 ∧
    SingularAt J.object origin ∧ ∀ p : J.base, p ≠ origin → ModeledAt J.object p 1 :=
  ⟨space,support,intersection,prime 0,prime 1,reduced,part_ne 0,part_ne 1,part_mul,singular,away⟩

end Node

end ANNS.ChapterIII.ComplexGeometry
