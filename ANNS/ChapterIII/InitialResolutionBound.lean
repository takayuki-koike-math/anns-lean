module

public import ANNS.ChapterIII.InitialResolutionPull
public import ANNS.ChapterIII.InitialResolutionDirection

/-! # ANNS III.2.71–72. Bounds for the number of steps in isolated neighborhoods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction Separated
variable {x : R.space} {K : Set R.space}
open PointBlowup PointPrincipal
open IsLocalRing

def BoundAt (I : DefiningIdeal R) (x : R.space) (n : ℕ) : Prop :=
  ∃ (L : LocRingSpC) (b : L ⟶ R), LocallyRingedSpace.IsOpenImmersion b.val ∧
    range b.val.base ∩ I.support = {x} ∧
    ∃ m ≤ n, Solved (extendIdeal b I) m True True

theorem BoundAt.pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {y : T.space} (h : BoundAt I (i.val.base y) n) :
    BoundAt (extendIdeal i I) y n := by
  obtain ⟨L,b,hb,he,m,hm,a⟩ := h
  have hh : range (enter i b).val.base ⊆ range b.val.base := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  have := enter_open i b
  obtain ⟨l,hl,e⟩ := sub_open _ _ hh
  obtain ⟨k,hk,u⟩ := a.pull l
  rw [← extend_comp,e] at u
  refine ⟨_,inclusion T (overlap i b),inferInstance,?_,k,hk.trans hm,by rwa [← extend_comp]⟩
  rw [OpenLift.incl_range,extend_support]
  have hy := he.ge (mem_singleton _)
  refine subset_antisymm ?_ (singleton_subset_iff.mpr hy)
  intro z hz
  exact (embedding i).injective (he.le hz)

theorem BoundAt.map (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {y : T.space} (h : BoundAt (extendIdeal i I) y n) : BoundAt I (i.val.base y) n := by
  obtain ⟨S,ρ,hρ,e,m,hm,a⟩ := h
  rw [extend_support] at e
  refine ⟨S,ρ ≫ i,comp_open _ _,?_,m,hm,by rwa [extend_comp]⟩
  apply subset_antisymm
  · rintro _ ⟨⟨z,rfl⟩,h⟩
    exact congrArg i.val.base (show ρ.val.base z = y from e.le ⟨⟨z,rfl⟩,h⟩)
  obtain ⟨⟨z,hz⟩,hy⟩ := e.ge (mem_singleton _)
  exact singleton_subset_iff.mpr ⟨⟨z,congrArg i.val.base hz⟩,hy⟩

theorem AlongSet.bound (a : AlongSet I π {x} n) (hc : I.IsCoherent)
    (v : ∃ V, IsOpen V ∧ V ∩ I.support = {x}) : BoundAt I x n := by
  obtain ⟨V,hv,he⟩ := v
  let U : Opens R.space := ⟨V,hv⟩
  have e : range (inclusion R U).val.base ∩ I.support = {x} := by
    rw [OpenLift.incl_range]
    exact he
  exact ⟨_,inclusion R U,inferInstance,e,a.solve_on _ hc e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
