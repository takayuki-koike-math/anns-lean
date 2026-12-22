module

public import ANNS.ChapterIII.SyncActualInterval

/-! # ANNS III.2.71–72. Non-isomorphic labels in an interval, counted on full restrictions -/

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

namespace OrderedBlowups

theorem interval_subset (a : OrderedBlowups π Z) (B C : LowerSet ℚ) (U : Opens R.space) :
    betweenLabels B C (a.changes U) ⊆ betweenLabels B C (a.active U) :=
  fun _ g => ⟨g.1,g.2.1,a.changes_subset U g.2.2⟩

theorem interval_active_changes (a : OrderedBlowups π Z) (u : range i.val.base = (U : Set R.space))
    (f : (betweenLabels B C (a.active (range i.val.base))).Finite) :
    (betweenLabels B C (a.changes U)).Finite := by
  rw [u] at f
  exact f.subset (a.interval_subset B C U)

theorem inOrder_filter (a : OrderedBlowups π Z) (u : range i.val.base = (U : Set R.space))
    (f : (betweenLabels B C (a.active (range i.val.base))).Finite)
    (g : (betweenLabels B C (a.changes U)).Finite) :
    ((inOrder _ f).filter fun t => decide (t ∈ a.changes U)) = inOrder _ g := by
  apply (sorted_filter (inOrder_sorted f) _).eq_of_mem_iff (inOrder_sorted g)
  intro t
  rw [List.mem_filter,decide_eq_true_eq,mem_inOrder,mem_inOrder,u]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨a.interval_subset B C U h,h.2.2⟩⟩

variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem interval_changes (a : OrderedBlowups π Z) (b : B ≤ C)
    (d : Square i q (a.level B).proj) (e : Square d.lift p (a.map b))
    (u : range i.val.base = (U : Set R.space))
    (f : (betweenLabels B C (a.active (range i.val.base))).Finite)
    (g : (betweenLabels B C (a.changes U)).Finite) :
    a.ChainAt i q p (inOrder _ g) := by
  rw [← a.inOrder_filter u f g]
  exact (a.interval b d e f).filter u

theorem interval_steps (a : OrderedBlowups π Z) (b : B ≤ C)
    (d : Square i q (a.level B).proj) (e : Square d.lift p (a.map b))
    (u : range i.val.base = (U : Set R.space))
    (f : (betweenLabels B C (a.active (range i.val.base))).Finite) :
    Steps p (d.lift.val.base ⁻¹' ((a.level B).proj.val.base ⁻¹' Z))
      (betweenLabels B C (a.changes U)).ncard := by
  have g := a.interval_active_changes u f
  have l := (a.interval_changes b d e u f g).steps
  have v : d.lift.val.base ⁻¹' ((a.level B).proj.val.base ⁻¹' Z) =
      q.val.base ⁻¹' (i.val.base ⁻¹' Z) := by
    ext y
    rw [mem_preimage,mem_preimage,d.point]
    rfl
  rwa [v,← inOrder_length g]

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
