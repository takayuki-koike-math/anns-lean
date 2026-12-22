module

public import ANNS.ChapterIII.ReductionOnBase
public import Oka.SteinExtension

/-! # ANNS III.2.157. The hull and point separation for the original structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 621000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

/-- The upper-bound description also defines the hull of the empty set.
The sections used here are sections on the original space, including its nilpotents. -/
def HolomorphicHull (R : LocRingSpC) (K : Set R.space) : Set R.space :=
  {x | ∀ (s : Sections R.space ⊤) (r : ℝ),
    (∀ z ∈ K, ‖R.value (U := ⊤) ⟨z,trivial⟩ s‖ ≤ r) →
      ‖R.value (U := ⊤) ⟨x,trivial⟩ s‖ ≤ r}

def HolomorphicallyConvex (R : LocRingSpC) : Prop :=
  ∀ K : Set R.space, IsCompact K → IsCompact (HolomorphicHull R K)

def SeparatesPoints (R : LocRingSpC) : Prop :=
  ∀ x y : R.space, x ≠ y → ∃ s : Sections R.space ⊤,
    R.value (U := ⊤) ⟨x,trivial⟩ s ≠ R.value (U := ⊤) ⟨y,trivial⟩ s

/-- The defining pair of conditions in III.2.157. Complex space hypotheses
are supplied separately, just as for the reduced and nonsingular predicates. -/
def SteinSpace (R : LocRingSpC) : Prop :=
  HolomorphicallyConvex R ∧ SeparatesPoints R

theorem hull_empty (R : LocRingSpC) : HolomorphicHull R ∅ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x h
  exact (not_le_of_gt (lt_of_lt_of_le (show (-1 : ℝ) < 0 by norm_num)
    (norm_nonneg _))) (h 0 (-1) (by simp))

theorem reduction_value (h : IsComplexSpace R) (s : Sections R.space ⊤) (x : R.space) :
    (ThickModel.functions h).val ((ThickModel.projection R).hom.app (op ⊤) s) x =
      R.value (U := ⊤) ⟨x,trivial⟩ s :=
  ThickModel.value_eq (R := R) (U := ⊤) ⟨x,trivial⟩ s h

theorem reduced_hull_subset (h : IsComplexSpace R) (K : Set R.space) :
    (ThickModel.functions h).hull K ⊆ HolomorphicHull R K := by
  intro x hx s r b
  rw [← reduction_value h]
  apply hx
  intro z k
  rw [reduction_value h]
  exact b z k

theorem reduced_convex (h : IsComplexSpace R) (u : HolomorphicallyConvex R) :
    ∀ K : Set R.space, IsCompact K → IsCompact ((ThickModel.functions h).hull K) :=
  fun K k ↦ (u K k).of_isClosed_subset ((ThickModel.functions h).hull_closed K)
    (reduced_hull_subset h K)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
