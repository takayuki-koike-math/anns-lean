module

public import ANNS.ChapterIII.PairCoverComparison

/-! # ANNS III.2.71–72. Checking and constructing a morphism on any two open pieces -/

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

variable (a : T ⟶ R) (b : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion a.val]
    [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range a.val.base ∨ x ∈ range b.val.base)

include hc in
theorem glue (f : T ⟶ L) (g : S ⟶ L)
    (he : ∀ {C : LocRingSpC} (i : C ⟶ T) (j : C ⟶ S),
      LocallyRingedSpace.IsOpenImmersion i.val → LocallyRingedSpace.IsOpenImmersion j.val →
      i ≫ a = j ≫ b → i ≫ f = j ≫ g) :
    ∃! u : R ⟶ L, a ≫ u = f ∧ b ≫ u = g := by
  let i := inclusion T (overlap a b)
  have hi := OpenLift.incl_open T (overlap a b)
  have h := enter_open a b
  obtain ⟨j,hj,hb⟩ := sub_open (enter a b) b (by
    rintro _ ⟨x,rfl⟩
    exact x.property)
  have e : i ≫ a = j ≫ b := hb.symm
  obtain ⟨Y⟩ := union_exists i j a b e
  obtain ⟨p,⟨hl,hr⟩,_⟩ := Y.descend a b e
  have ho (x : T.space) (y : S.space) (hx : a.val.base x = b.val.base y) :
      ∃ z : (T.restrict (overlap a b)).space, i.val.base z = x ∧ j.val.base z = y := by
    let z : (T.restrict (overlap a b)).space := ⟨x,y,hx.symm⟩
    refine ⟨z,rfl,(embedding b).injective ?_⟩
    exact (map_comp j b hb z).trans hx
  obtain ⟨d,rfl⟩ := Y.compare a b p hl hr hc ho
  obtain ⟨u,⟨hu,hv⟩,_⟩ := Y.descend f g (he i j hi hj e)
  refine ⟨d.inv ≫ u,⟨?_,?_⟩,?_⟩
  · refine (congrArg (fun k : T ⟶ R => k ≫ d.inv ≫ u) hl.symm).trans ?_
    rw [Category.assoc,d.hom_inv_id_assoc,hu]
  · refine (congrArg (fun k : S ⟶ R => k ≫ d.inv ≫ u) hr.symm).trans ?_
    rw [Category.assoc,d.hom_inv_id_assoc,hv]
  · rintro v ⟨h₁,h₂⟩
    apply (cancel_epi d.hom).mp
    rw [d.hom_inv_id_assoc]
    apply Y.hom_ext
    · rw [← Category.assoc,hl,h₁,hu]
    · rw [← Category.assoc,hr,h₂,hv]

include hc in
theorem hom_ext {u v : R ⟶ L} (h₁ : a ≫ u = a ≫ v) (h₂ : b ≫ u = b ≫ v) : u = v :=
  (glue a b hc (a ≫ v) (b ≫ v) (fun i j _ _ e => by
    rw [← Category.assoc,e,Category.assoc])).unique ⟨h₁,h₂⟩ ⟨rfl,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
