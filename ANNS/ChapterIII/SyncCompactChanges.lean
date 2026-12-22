module

public import ANNS.ChapterIII.SyncStableFactor

/-! # ANNS III.2.71–72. Exact decompositions on a basis of neighborhoods of any compact set -/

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

theorem retained_subset (a : OrderedBlowups π Z) (c : IsCompact K)
    (v : K ⊆ V) (b : (a.changes V).Finite) :
    (a.retained K c).Sublist (a.changed V b) := by
  suffices (a.retained K c) = (a.changed V b).filter (fun t => decide (t ∈ a.meeting K)) by
    rw [this]
    exact List.filter_sublist
  apply (a.retained_sorted c).eq_of_mem_iff (sorted_filter (changed_sorted b) _)
  intro y
  rw [mem_retained,List.mem_filter,decide_eq_true_eq,mem_changed]
  exact ⟨fun h => ⟨meeting_iff.mp h V v,h⟩,And.right⟩

theorem Stable.length_le (b : a.Stable K U) (v : K ⊆ V) (g : (a.changes V).Finite) :
    (a.changes U).ncard ≤ (a.changes V).ncard := by
  rw [b.changes b.inside le_rfl]
  exact Set.ncard_le_ncard (fun _ ht => meeting_iff.mp ht V v) g

end OrderedBlowups

/-- Arbitrarily small neighborhoods realizing the exact list of stages
that cannot be removed by shrinking to the compact set. -/
theorem ResolvedFamily.neighborhood (s : ResolvedFamily π) (c : IsCompact K) (v : K ⊆ V) :
    ∃ U : Opens R.space, closure (U : Set R.space) ⊆ V ∧ s.order.Stable K U ∧
      ∀ (G J : LocRingSpC) (i : G ⟶ R) (q : J ⟶ G) [LocallyRingedSpace.IsOpenImmersion i.val],
        Square i q π → K ⊆ range i.val.base → range i.val.base ⊆ (U : Set R.space) →
        LogResolution (singularIdeal G) q ∧
        s.order.ChainAt i (𝟙 G) q (s.order.labels K (s.order.finite K c)) ∧
        s.order.ChainAt i (𝟙 G) q (s.order.retained K c) ∧
        Steps q (singular G) (s.order.meeting K).ncard := by
  obtain ⟨U,j,b⟩ := s.order.stable_window c v
  refine ⟨U,j,b,?_⟩
  intro G J i q hi d k u
  have f := b.factor c d k u
  have m := b.compact.of_isClosed_subset isClosed_closure (closure_mono u)
  refine ⟨(s.on_square d m).1,f.1,f.2,?_⟩
  have g : Steps q (i.val.base ⁻¹' singular R) (s.order.retained K c).length := f.2.steps
  rwa [s.order.retained_length,SingularLocus.preimage_open] at g

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
