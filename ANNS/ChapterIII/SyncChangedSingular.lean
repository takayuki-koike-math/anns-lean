module

public import ANNS.ChapterIII.SyncChangeCriterion

/-! # ANNS III.2.71–72. The union of the genuinely nontrivial loci is precisely the singular locus -/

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

/-- Independent of the chosen factorization and of the labels, even if
the two factorizations use different prescribed exceptional sets. -/
theorem same_change_union (a : OrderedBlowups π Z) (b : OrderedBlowups π K) :
    (⋃ t, a.changeSupport t) = ⋃ t, b.changeSupport t := by
  ext x
  rw [in_change_union,in_change_union]

theorem singular_subset (a : OrderedBlowups π Z) (h : IsComplexManifold T) :
    singular R ⊆ ⋃ t, a.changeSupport t := by
  intro x hx
  apply in_change_union.mpr
  intro V hv v
  obtain ⟨d⟩ := identity_restriction v
  let i := inclusion R V
  obtain ⟨y,rfl⟩ := (OpenLift.incl_range R V).ge hv
  have k : y ∈ i.val.base ⁻¹' singular R := hx
  rw [SingularLocus.preimage_open,smooth_singular (manifold d.lift h)] at k
  exact k

theorem changes_singular (a : OrderedBlowups π (singular R)) (h : IsComplexManifold T) :
    (⋃ t, a.changeSupport t) = singular R :=
  Subset.antisymm (iUnion_subset fun t => (a.changeSupport_subset t).trans (a.inside t))
    (a.singular_subset h)

theorem changes_empty_iff (a : OrderedBlowups π (singular R)) (h : IsComplexManifold T) :
    a.changes U = ∅ ↔ (U : Set R.space) ⊆ regular R := by
  rw [← a.iso_iff_no_changes,a.iso_iff_disjoint,a.changes_singular h,Set.disjoint_left]
  exact ⟨fun g _ hx => not_not.mp (fun h => g hx h),fun g _ hx u => u (g hx)⟩

end OrderedBlowups

theorem ResolvedFamily.change_loci (a : ResolvedFamily π) :
    LocallyFinite a.order.changeSupport ∧ (∀ t, IsClosed (a.order.changeSupport t)) ∧
      (⋃ t, a.order.changeSupport t) = singular R ∧
      ∀ U : Opens R.space, IsoOver π U ↔ (U : Set R.space) ⊆ regular R :=
  ⟨a.order.changeSupport_locallyFinite,a.order.changeSupport_closed,
    a.order.changes_singular a.log.smooth,fun _ =>
      a.order.iso_iff_no_changes.trans (a.order.changes_empty_iff a.log.smooth)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
