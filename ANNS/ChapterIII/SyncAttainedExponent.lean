module

public import ANNS.ChapterIII.SyncRadicalOfSections

/-! # ANNS III.2.71–72. The optimal exponent is attained on every nonempty compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}

namespace ReducedExceptional

theorem upperSemicontinuous_index (h : IsComplexSpace R)
    (f : LocallyFinitelyGenerated A.asModule) : UpperSemicontinuous (index h A) := by
  intro x m hm
  exact (index_near h f x).mono fun _ e => lt_of_le_of_lt e hm

theorem index_le_compact (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (c : IsCompact K) (hx : x ∈ K) : index h A x ≤ compactIndex h f c :=
  (index_le h A x _).mpr (((compactIndex_le h f c _).mp le_rfl) x hx)

theorem compact_attained (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (c : IsCompact K) (e : K.Nonempty) : ∃ x ∈ K, index h A x = compactIndex h f c := by
  by_contra! b
  have l : ∀ x ∈ K, index h A x < compactIndex h f c :=
    fun x hx => lt_of_le_of_ne (index_le_compact h f c hx) (b x hx)
  obtain ⟨x,hx⟩ := e
  have hp := lt_of_le_of_lt (Nat.zero_le _) (l x hx)
  have u : compactIndex h f c ≤ compactIndex h f c - 1 :=
    (compactIndex_le _ _ _ _).mpr fun y hy => (index_le _ _ _ _).mp
      (Nat.le_sub_one_of_lt (l y hy))
  exact (Nat.sub_lt hp Nat.one_pos).not_ge u

theorem compactIndex_zero (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (c : IsCompact K) : compactIndex h f c = 0 ↔ Disjoint K A.support := by
  rw [← Nat.le_zero,compactIndex_le,bound_on_iff,excess_zero]
  exact ⟨fun e => Set.disjoint_left.mpr fun _ hx => e hx,
    fun d _ hx => Set.disjoint_left.mp d hx⟩

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
