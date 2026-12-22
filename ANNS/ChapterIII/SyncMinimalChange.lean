module

public import ANNS.ChapterIII.SyncProjectedBad
public import ANNS.ChapterIII.ExclusiveComponents

/-! # ANNS III.2.71–72. The minimal analytic exceptional set of an ordered composition -/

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
variable {V W : Opens R.space} {x : R.space} {F : ℚ → Set R.space}
open QuotientCoherence (germAt local_relations)
variable {I : DefiningIdeal R} {A : Type} [CommRing A] [IsLocalRing A]
    {ι : Type} [Fintype ι] {n m : ℕ}

namespace OrderedBlowups

/-- Any selection of the non-isomorphic loci, including a half-open
interval of labels, has analytic union. -/
theorem selected_analytic (a : OrderedBlowups π Z) (S : Set ℚ) :
    AnalyticSubset R (⋃ t ∈ S, a.changeSupport t) := by
  have h := Weil.locally_finite_union a.target.target (fun t : S => a.changeSupport t.val)
    (a.changeSupport_locallyFinite.comp_injective Subtype.val_injective)
    (fun t => a.analytic_changeSupport t.val)
  simpa only [iUnion_subtype] using h

theorem union_analytic (a : OrderedBlowups π Z) :
    AnalyticSubset R (⋃ t, a.changeSupport t) :=
  Weil.locally_finite_union a.target.target a.changeSupport a.changeSupport_locallyFinite
    a.analytic_changeSupport

theorem union_subset (a : OrderedBlowups π Z) (h : Over π K) :
    (⋃ t, a.changeSupport t) ⊆ K := by
  intro y hy
  by_contra e
  exact in_change_union.mp hy (outside h.analytic) e h.off

theorem over_union (a : OrderedBlowups π Z) : Over π (⋃ t, a.changeSupport t) := by
  let U := outside a.union_analytic
  have f : IsoOver π U :=
    a.iso_iff_disjoint.mpr (Set.disjoint_left.mpr fun _ v h => v h)
  obtain ⟨d⟩ := identity_restriction f
  have g := a.target
  refine ⟨g.source,g.target,g.sourceReduced,g.targetReduced,g.proper,g.onto,a.union_analytic,
    g.dense.mono (preimage_mono (compl_subset_compl.mpr (a.union_subset g))),?_⟩
  refine ⟨_,d.lift,d.immersion,?_,?_⟩
  · rw [d.full,OpenLift.incl_range]; rfl
  rw [d.on_id]
  infer_instance

theorem least_exceptional (a : OrderedBlowups π Z) :
    IsLeast {K | Over π K} (⋃ t, a.changeSupport t) :=
  ⟨a.over_union,fun _ b => a.union_subset b⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
