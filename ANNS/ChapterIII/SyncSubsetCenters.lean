module

public import ANNS.ChapterIII.SyncSubsetSource

/-! # ANNS III.2.71–72. Local finiteness in the original ambient space -/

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

/-- The image of a center in the original ambient space. -/
def footprint (a : ResolvedFamily s.map) (t : ℚ) : Set R.space :=
  (vanishing R Z).j '' a.order.support t

theorem footprint_closed (a : ResolvedFamily s.map) (t : ℚ) : IsClosed (a.footprint t) :=
  (vanishing R Z).inclusion_closed.isClosedMap _ (a.order.closed t)

theorem footprint_union (a : ResolvedFamily s.map) :
    (⋃ t, a.footprint t) = singularPart R Z := by
  unfold footprint
  rw [← Set.image_iUnion,a.covers]
  rfl

theorem footprint_meets (a : ResolvedFamily s.map) (K : Set R.space) (t : ℚ) :
    (K ∩ a.footprint t).Nonempty ↔
    ((vanishing R Z).j ⁻¹' K ∩ a.order.support t).Nonempty := by
  constructor
  · rintro ⟨_,hx,y,hy,rfl⟩
    exact ⟨y,hx,hy⟩
  rintro ⟨y,hx,hy⟩
  exact ⟨_,hx,y,hy,rfl⟩

theorem footprint_finite (a : ResolvedFamily s.map) {K : Set R.space} (c : IsCompact K) :
    {t | (K ∩ a.footprint t).Nonempty}.Finite := by
  have h : IsCompact ((vanishing R Z).j ⁻¹' K) :=
    (vanishing R Z).inclusion_closed.isProperMap.isCompact_preimage c
  exact (a.order.finite _ h).subset fun t ht => (a.footprint_meets K t).mp ht

theorem footprint_locallyFinite (a : ResolvedFamily s.map) (h : IsComplexSpace R) :
    LocallyFinite a.footprint := by
  let _ := remark_2_30 h
  intro x
  obtain ⟨K,c,v⟩ := exists_compact_mem_nhds x
  refine ⟨K,v,?_⟩
  simpa only [inter_comm] using a.footprint_finite c

end ResolvedFamily

theorem compact_singular_part (c : IsCompact (singularPart R Z)) :
    IsCompact (singular (subspace R Z)) := by
  have e : Function.Injective (vanishing R Z).j := (vanishing R Z).inclusion_closed.injective
  have k : IsCompact ((vanishing R Z).j ⁻¹' (singularPart R Z)) :=
    (vanishing R Z).inclusion_closed.isProperMap.isCompact_preimage c
  unfold singularPart at k
  rwa [preimage_image_eq _ e] at k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
