module

public import ANNS.ChapterIII.OpenMapMorphism

/-! # ANNS III.2.71–72. Descent of a lift with uniqueness on each open part -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L B C : LocRingSpC} {α : Type}
open Modification IdentityGluing Cartier Cartier.Pullback
open QuotientCoherence (germAt germAt_res)
attribute [local instance] OpenLift.incl_open
variable {U : Opens R.space} {V : Opens T.space} {x : T.space}

attribute [local instance] Family.immersion
variable (D : Family T R α)

theorem hom_ext {f g : T ⟶ R}
    (h : ∀ x : T.space, ∃ (P : LocRingSpC) (i : P ⟶ T),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧ i ≫ f = i ≫ g) :
    f = g := by
  apply read_ext
  · apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨P,i,_,⟨p,rfl⟩,e⟩ := h x
    exact congrArg (fun u : P ⟶ R => u.val.base p) e
  intro U s x hx hy
  obtain ⟨P,i,hi,⟨p,rfl⟩,e⟩ := h x
  have k := read_congr e s p hx hy
  rw [read_comp,read_comp] at k
  exact (openStalk i p).injective k

theorem Family.glue (D : Family T R α) :
    ∃! f : T ⟶ R, ∀ j, D.i j ≫ f = D.v j := by
  refine ⟨D.map,D.map_on,?_⟩
  intro u hu
  apply hom_ext
  intro x
  obtain ⟨j,hj⟩ := D.cover x
  exact ⟨_,D.i j,D.immersion j,hj,(hu j).trans (D.map_on j).symm⟩

/-- A property of a local arrow, stable under restriction and unique
among arrows on the same open piece, is realized globally as soon as
one can exhibit a solution around each point. -/
theorem assemble (P : ∀ {S : LocRingSpC}, (S ⟶ T) → (S ⟶ R) → Prop)
    (res : ∀ {S L : LocRingSpC} (i : S ⟶ T) (v : S ⟶ R) (j : L ⟶ S),
      LocallyRingedSpace.IsOpenImmersion i.val → LocallyRingedSpace.IsOpenImmersion j.val →
      P i v → P (j ≫ i) (j ≫ v))
    (uniq : ∀ {S : LocRingSpC} (i : S ⟶ T) (u v : S ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val → P i u → P i v → u = v)
    (loc : ∀ x : T.space, ∃ (S : LocRingSpC) (i : S ⟶ T) (v : S ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧ P i v) :
    ∃ f : T ⟶ R, ∀ x : T.space, ∃ (S : LocRingSpC) (i : S ⟶ T),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧ P i (i ≫ f) := by
  choose S i v hi hx hp using loc
  have he : ∀ {C : LocRingSpC} (j k : T.space) (a : C ⟶ S j) (b : C ⟶ S k),
      LocallyRingedSpace.IsOpenImmersion a.val → LocallyRingedSpace.IsOpenImmersion b.val →
      a ≫ i j = b ≫ i k → a ≫ v j = b ≫ v k := by
    intro C j k a b ha hb e
    have := hi j
    apply uniq (a ≫ i j) _ _ (comp_open _ _) (res _ _ a (hi j) ha (hp j))
    rw [e]
    exact res _ _ b (hi k) hb (hp k)
  let D : Family T R T.space := ⟨S,i,hi,fun x => ⟨x,hx x⟩,v,he⟩
  refine ⟨D.map,fun x => ⟨_,D.i x,hi x,hx x,?_⟩⟩
  rw [D.map_on]
  exact hp x

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
