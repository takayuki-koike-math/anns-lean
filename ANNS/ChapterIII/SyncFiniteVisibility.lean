module

public import ANNS.ChapterIII.SyncSubsetCenters

/-! # ANNS III.2.71–72. Finite decompositions when only the singular part is relatively compact -/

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

open LocalBlowups Integration
variable {R T G J : LocRingSpC} {π : T ⟶ R} {A Z : Set R.space} {n : ℕ}
variable {s : Integration.Source R Z} {U : Opens R.space} {t : ℚ}

namespace ResolvedFamily

variable {i : G ⟶ R} {q : J ⟶ G}

/-- It suffices to see finitely many centers. No compactness is required
of the whole open set. -/
theorem on_visible (a : ResolvedFamily π) [LocallyRingedSpace.IsOpenImmersion i.val]
    (d : Square i q π) (f : (a.order.active (range i.val.base)).Finite) :
    LogResolution (singularIdeal G) q ∧
      Steps q (singular G) (a.order.active (range i.val.base)).ncard ∧
      a.order.ChainAt i (𝟙 G) q (a.order.labels (range i.val.base) f) := by
  have b := a.log.pull d
  rw [singular_ideal_pull] at b
  have g := a.order.steps d f
  rw [SingularLocus.preimage_open] at g
  refine ⟨⟨b.smooth,?_,b.modification,b.principal⟩,g,a.order.decomposition d f⟩
  rw [singular_support b.modification.target]
  exact ⟨_,g⟩

theorem finite_over (a : ResolvedFamily π) {E K : Set R.space} (c : IsCompact K)
    (e : E ∩ singular R ⊆ K) :
    (a.order.active E).Finite := by
  refine (a.order.finite K c).subset ?_
  rintro t ⟨x,hx,hy⟩
  exact ⟨x,e ⟨hx,a.order.inside t hy⟩,hy⟩

theorem on_subset_open (a : ResolvedFamily s.map) (U : Opens R.space)
    {K : Set R.space} (c : IsCompact K) (e : (U : Set R.space) ∩ singularPart R Z ⊆ K) :
    let S := subspace R Z
    let V : Opens S.space := preOpen (vanishing R Z).inclusionMap U
    (a.order.changes V).Finite ∧
      ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ ((U : Set R.space) ∩ a.footprint t).Nonempty) ∧
        ∃ (J : LocRingSpC) (q : J ⟶ S.restrict V),
          Nonempty (Square (inclusion S V) q s.map) ∧
          a.order.ChainAt (inclusion S V) (𝟙 _) q l ∧
          Steps q (singular (S.restrict V)) l.length ∧ LogResolution (singularIdeal (S.restrict V)) q := by
  intro S V
  have h : IsCompact ((vanishing R Z).j ⁻¹' K) :=
    (vanishing R Z).inclusion_closed.isProperMap.isCompact_preimage c
  have m : (a.order.active (V : Set S.space)).Finite := by
    apply a.finite_over h
    exact fun y hy => e ⟨hy.1,y,hy.2,rfl⟩
  have f : (a.order.active (range (inclusion S V).val.base)).Finite := by
    rwa [OpenLift.incl_range]
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image (inclusion S V) s.map
  obtain ⟨r,b,w⟩ := a.on_visible d f
  refine ⟨m.subset (a.order.changes_subset V),_,a.order.sorted f,?_,J,q,⟨d⟩,w,?_,r⟩
  · intro t
    rw [a.order.mem_labels,OpenLift.incl_range,a.footprint_meets]
    rfl
  rwa [a.order.label_count]

end ResolvedFamily

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
