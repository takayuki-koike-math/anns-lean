module

public import ANNS.ChapterIII.ResolutionTowerSingular

/-! # ANNS III.2.71–72. Restriction and transitivity of resolutions near one point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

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
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction
variable {x : R.space} {K : Set R.space}

theorem Solved.pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Solved I n snc inv) : ∃ m ≤ n, Solved (extendIdeal i I) m snc inv := by
  obtain ⟨G,π,t,k,s,u⟩ := a
  obtain ⟨S,ρ,m,hm,v,hS,⟨D⟩⟩ := smooth_steps i t k
  refine ⟨m,hm,S,ρ,by rwa [extend_support],hS,fun b => ?_,fun b => ?_⟩
  · rw [extend_support]
    exact simple_square D (s b)
  rw [← D.ideal]
  exact invertible_pull D.lift (u b)

/-- A finite resolution on some neighborhood of x, without a condition
on the other points of the support in that neighborhood. -/
def NearPoint (I : DefiningIdeal R) (x : R.space) (snc inv : Prop) : Prop :=
  ∃ (L : LocRingSpC) (b : L ⟶ R), LocallyRingedSpace.IsOpenImmersion b.val ∧
    x ∈ range b.val.base ∧ ∃ n, Solved (extendIdeal b I) n snc inv

theorem NearPoint.pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {y : T.space} (h : NearPoint I (i.val.base y) snc inv) :
    NearPoint (extendIdeal i I) y snc inv := by
  obtain ⟨L,b,hb,hy,n,s⟩ := h
  have hh : range (enter i b).val.base ⊆ range b.val.base := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  have := enter_open i b
  obtain ⟨l,hl,e⟩ := sub_open _ _ hh
  obtain ⟨m,_,q⟩ := s.pull l
  refine ⟨_,inclusion T (overlap i b),inferInstance,⟨⟨y,hy⟩,rfl⟩,m,?_⟩
  rw [← extend_comp,e] at q
  rwa [← extend_comp]

theorem NearPoint.isolate (h : NearPoint I x snc inv)
    (v : ∃ V, IsOpen V ∧ V ∩ I.support = {x}) :
    AtPoint I x snc inv := by
  obtain ⟨L,b,hb,hx,n,s⟩ := h
  obtain ⟨V,hv,he⟩ := v
  let U : Opens R.space := ⟨V ∩ range b.val.base,hv.inter (embedding b).isOpen_range⟩
  let u := inclusion R U
  have hs : range u.val.base ⊆ range b.val.base := by
    rw [OpenLift.incl_range]
    exact inter_subset_right
  obtain ⟨l,hl,e⟩ := sub_open u b hs
  obtain ⟨m,_,q⟩ := s.pull l
  rw [← extend_comp,e] at q
  refine ⟨_,u,inferInstance,?_,m,q⟩
  rw [OpenLift.incl_range]
  have b' := he.ge (mem_singleton x)
  exact subset_antisymm (fun _ hz => he.le ⟨hz.1.1,hz.2⟩)
    (singleton_subset_iff.mpr ⟨⟨b'.1,hx⟩,b'.2⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
