module

public import ANNS.ChapterIII.SyncChangedLabels

/-! # ANNS III.2.71–72. The original arrow as a composite of the non-isomorphic stages alone -/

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
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}

namespace OrderedBlowups

theorem restrict_changed {V : Opens R.space} (h : U ≤ V) (c : (a.changes V).Finite) :
    ((a.changed V c).filter fun t => decide (t ∈ a.changes U)) =
      a.changed U (c.subset (a.changes_mono h)) := by
  apply (sorted_filter (changed_sorted c) _).eq_of_mem_iff (changed_sorted _)
  intro y
  rw [List.mem_filter,decide_eq_true_eq,mem_changed,mem_changed]
  exact and_iff_right_of_imp fun k => a.changes_mono h k

variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem chain_of_changes (d : Square i q π) (u : range i.val.base = (U : Set R.space))
    (f : (a.active (range i.val.base)).Finite) (c : (a.changes U).Finite) :
    a.ChainAt i (𝟙 G) q (a.changed U c) := by
  rw [← filter_labels u f c]
  exact (a.decomposition d f).filter u

/-- Count only non-isomorphic restrictions, not all the nonempty centers.
This makes no claim of minimality among other factorizations. -/
theorem steps_of_changes (a : OrderedBlowups π Z) (d : Square i q π)
    (u : range i.val.base = (U : Set R.space)) (f : (a.active (range i.val.base)).Finite) :
    Steps q (i.val.base ⁻¹' Z) (a.changes U).ncard := by
  have c : (a.changes U).Finite := by
    rw [u] at f
    exact f.subset (a.changes_subset U)
  rw [← length_changed c]
  exact (chain_of_changes d u f c).steps

theorem exact_changes (a : OrderedBlowups π Z) (d : Square i q π)
    (u : range i.val.base = (U : Set R.space)) (c : IsCompact (closure (U : Set R.space))) :
    (a.changes U).Finite ∧
      a.ChainAt i (𝟙 G) q (a.changed U (a.finite_changes U c)) ∧
      Steps q (i.val.base ⁻¹' Z) (a.changes U).ncard := by
  have f := a.active_finite (K := range i.val.base) (by rwa [u])
  exact ⟨a.finite_changes U c,chain_of_changes d u f _,a.steps_of_changes d u f⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
