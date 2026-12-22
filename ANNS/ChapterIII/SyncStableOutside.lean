module

public import ANNS.ChapterIII.SyncIntervalChanges

/-! # ANNS III.2.71–72. Control near a compact together with the whole unmodified region -/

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

theorem full_window (a : OrderedBlowups π Z) (k : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ Zᶜ ⊆ U ∧ a.active U = a.active K ∧ a.changes U = a.meeting K := by
  obtain ⟨V,_,b⟩ := a.stable_window (V := ⊤) k (subset_univ _)
  let U := V ⊔ outside a.target.analytic
  have u : V ≤ U := le_sup_left
  have h : K ⊆ U := b.inside.trans u
  have m : ∀ x ∈ U, x ∈ Z → x ∈ V := fun _ hx hz =>
    Or.resolve_right hx (fun g => g hz)
  refine ⟨U,h,fun _ g => Or.inr g,Subset.antisymm ?_ (a.active_mono h),?_⟩
  · rintro t ⟨x,hx,ht⟩
    exact (b.visible b.inside le_rfl).le ⟨x,m x hx (a.inside t ht),ht⟩
  rw [← a.meeting_open]
  refine Subset.antisymm ?_ (a.meeting_mono h)
  rintro t ⟨x,hx,ht⟩
  exact (b.changes b.inside le_rfl).le (changes_meet.mpr
    ⟨x,m x hx (a.inside t (a.changeSupport_subset t ht)),ht⟩)

/-- The support condition may be tested on the projection of a compact
subset of the lower level. -/
theorem covered_by_full {q : J ⟶ R.restrict U} {j : P ⟶ (a.level B).obj}
    {K₀ : Set (a.level B).obj.space}
    (k : (a.level B).proj.val.base '' K₀ ⊆ (U : Set R.space))
    (v : Zᶜ ⊆ U) (d : Square (inclusion R U) q (a.level B).proj)
    (c : range j.val.base ∩ (a.level B).proj.val.base ⁻¹' Z ⊆ K₀) :
    range j.val.base ⊆ range d.lift.val.base := by
  rw [d.full,OpenLift.incl_range]
  intro y hy
  by_cases h : (a.level B).proj.val.base y ∈ Z
  · exact k (mem_image_of_mem _ (c ⟨hy,h⟩))
  exact v h

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
