module

public import ANNS.ChapterIII.IdentityExtension

/-! # ANNS III.2.71–72. Separation and countability over the two opens -/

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

theorem countable_cover (a : T ⟶ G) (d : S ⟶ G)
    [LocallyRingedSpace.IsOpenImmersion a.val] [LocallyRingedSpace.IsOpenImmersion d.val]
    [SecondCountableTopology T.space] [SecondCountableTopology S.space]
    (cov : ∀ x : G.space, x ∈ range a.val.base ∨ x ∈ range d.val.base) :
    SecondCountableTopology G.space := by
  have ho := (embedding a).isOpenMap.sumElim (embedding d).isOpenMap
  have hh := a.val.base.hom.continuous.sumElim d.val.base.hom.continuous
  refine Topology.IsOpenQuotientMap.secondCountableTopology
    (X := T.space ⊕ S.space) (π := Sum.elim a.val.base d.val.base)
    { isOpenMap := ho, continuous := hh, surjective := ?_ }
  intro x
  rcases cov x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact ⟨.inl y,rfl⟩
  · exact ⟨.inr y,rfl⟩

theorem separate_in (a : T ⟶ G) [LocallyRingedSpace.IsOpenImmersion a.val]
    [T2Space T.space] {x y : G.space} (h : x ≠ y)
    (hx : x ∈ range a.val.base) (hy : y ∈ range a.val.base) :
    ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation (X := T.space) (show x ≠ y from
    fun e => h (congrArg a.val.base e))
  exact ⟨_,_,(embedding a).isOpenMap _ hu,(embedding a).isOpenMap _ hv,
    ⟨_,hx,rfl⟩,⟨_,hy,rfl⟩,Set.disjoint_image_of_injective (embedding a).injective hd⟩

namespace Square
variable (D : Square i ρ π) (B : Square b (𝟙 L) π)
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)

include D B hc in
theorem countable [SecondCountableTopology S.space] [SecondCountableTopology L.space] :
    SecondCountableTopology G.space := by
  have := D.immersion
  have := B.immersion
  exact countable_cover _ _ (D.cover B hc)

include D B hc in
theorem hausdorff [T2Space S.space] [T2Space L.space] [T2Space R.space] :
    T2Space G.space := by
  have := D.immersion
  have := B.immersion
  constructor
  intro x y h
  by_cases e : π.val.base x = π.val.base y
  · rcases hc (π.val.base x) with hx | hx
    · exact separate_in D.lift h (D.full.ge hx) (D.full.ge (by rw [mem_preimage,← e]; exact hx))
    · exact separate_in B.lift h (B.full.ge hx) (B.full.ge (by rw [mem_preimage,← e]; exact hx))
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation (X := R.space) e
  exact ⟨_,_,hu.preimage π.val.base.hom.continuous,hv.preimage π.val.base.hom.continuous,
    hx,hy,hd.preimage π.val.base⟩

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
