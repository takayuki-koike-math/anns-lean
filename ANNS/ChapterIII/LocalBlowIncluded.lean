module

public import ANNS.ChapterIII.LocalBlowChart

/-! # ANNS III.2.71–72. Transitions between full open restrictions in a directed family -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}

namespace Chart

/-- C is a full open restriction of D over the common base. -/
def Included (C D : Chart W) : Prop :=
  ∃ j : C.top ⟶ D.top, LocallyRingedSpace.IsOpenImmersion j.val ∧
    j ≫ D.map = C.map ∧ range j.val.base = D.map.val.base ⁻¹' (C.region : Set R.space)

theorem Included.refl (C : Chart W) : C.Included C := by
  refine ⟨𝟙 _,iso_open (Iso.refl _),Category.id_comp _,?_⟩
  ext z
  exact ⟨fun _ => C.inside z,fun _ => ⟨z,rfl⟩⟩

theorem Included.region (a : C.Included D) : C.region ≤ D.region := by
  obtain ⟨v,_,e,_⟩ := a
  intro x hx
  obtain ⟨p,rfl⟩ := C.range_map.ge hx
  rw [← e]
  exact D.inside (v.val.base p)

theorem Included.trans (a : C.Included D) (b : D.Included E) : C.Included E := by
  have r := a.region
  obtain ⟨j,hj,p,m⟩ := a
  obtain ⟨v,hv,t,l⟩ := b
  refine ⟨j ≫ v,comp_open j v,by rw [Category.assoc,t,p],?_⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change E.map.val.base (v.val.base (j.val.base x)) ∈ C.region
    rw [map_comp _ _ t, map_comp _ _ p]
    exact C.inside x
  intro h
  obtain ⟨y,rfl⟩ := l.ge (r h)
  have z : D.map.val.base y ∈ C.region := by rw [← t]; exact h
  obtain ⟨x,rfl⟩ := m.ge z
  exact ⟨x,rfl⟩

theorem Included.lift (a : C.Included E) (b : D.Included E)
    (i : T ⟶ C.top) [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (h : ∀ x, (i ≫ C.map).val.base x ∈ D.region) :
    ∃! f : T ⟶ D.top, f ≫ D.map = i ≫ C.map := by
  obtain ⟨v,hv,e,_⟩ := a
  obtain ⟨j,hj,p,m⟩ := b
  have c : range (i ≫ v).val.base ⊆ range j.val.base := by
    rintro _ ⟨x,rfl⟩
    apply m.ge
    change E.map.val.base (v.val.base (i.val.base x)) ∈ D.region
    rw [map_comp _ _ e]
    exact h x
  let f := OpenLift.factor j (i ≫ v) c
  have q : f ≫ D.map = i ≫ C.map := by
    rw [← p,← Category.assoc,show f ≫ j = i ≫ v from OpenLift.factor_comp _ _ _,Category.assoc,e]
  refine ⟨f,q,?_⟩
  intro u hu
  apply D.unique (space_out i C.proper.source)
    (ReducedFunctions.reduced_open i C.proper.sourceReduced) _ (hu.trans q.symm)
  rw [q]
  exact C.dense.preimage hi.base_open.isOpenMap

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
