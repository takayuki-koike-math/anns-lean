module

public import ANNS.ChapterIII.IdentityCharts

/-! # ANNS III.2.71–72. The reduced complex space obtained by gluing -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion

theorem reduced_in (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Reduced T) (x : T.space) : IsReduced (LocalRing R (i.val.base x)) := by
  have := h x
  exact isReduced_of_injective (openStalk i x) (openStalk i x).injective

theorem space_cover (a : T ⟶ G) (d : S ⟶ G)
    [LocallyRingedSpace.IsOpenImmersion a.val] [LocallyRingedSpace.IsOpenImmersion d.val]
    (cov : ∀ x : G.space, x ∈ range a.val.base ∨ x ∈ range d.val.base)
    (sep : T2Space G.space) (h : IsComplexSpace T) (k : IsComplexSpace S) :
    IsComplexSpace G := by
  have := h.countable
  have := k.countable
  refine ⟨sep,countable_cover _ _ cov,?_⟩
  intro x
  rcases cov x with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact space_in a h x
  · exact space_in d k x

theorem reduced_cover (a : T ⟶ G) (d : S ⟶ G)
    [LocallyRingedSpace.IsOpenImmersion a.val] [LocallyRingedSpace.IsOpenImmersion d.val]
    (cov : ∀ x : G.space, x ∈ range a.val.base ∨ x ∈ range d.val.base)
    (h : Reduced T) (k : Reduced S) : Reduced G := by
  intro x
  rcases cov x with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact reduced_in a h x
  · exact reduced_in d k x

namespace Square
variable (D : Square i ρ π) (B : Square b (𝟙 L) π)
    [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)

include D B hc in
theorem source (h : IsComplexSpace R) (ht : IsComplexSpace S) : IsComplexSpace G := by
  have ht' := space_out b h
  have := ht.hausdorff
  have := ht'.hausdorff
  have := h.hausdorff
  exact space_cover _ _ (D.cover B hc) (D.hausdorff B hc) ht ht'

include D B hc in
theorem reduced (hr : Reduced R) (hs : Reduced S) : Reduced G :=
  reduced_cover _ _ (D.cover B hc) hs (ReducedFunctions.reduced_open b hr)

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
