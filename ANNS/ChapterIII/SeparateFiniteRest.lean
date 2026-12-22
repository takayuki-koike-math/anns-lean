module

public import ANNS.ChapterIII.SeparateFinitePieces

/-! # ANNS III.2.71–72. Restricting the remaining family to the complement of one piece -/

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

variable {j : α}

theorem Family.first (a : Family I (insert j F) P r snc inv) (hj : j ∉ F) :
    ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
      Side i (P j) (⋃ k ∈ F, P k) ∧ Solved (extendIdeal i I) (r j) snc inv := by
  obtain ⟨T,i,hi,hs,he,h⟩ := a.piece j (Finset.mem_insert_self _ _)
  refine ⟨T,i,hi,⟨hs,?_⟩,h⟩
  intro x hx hz
  obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hz
  exact he k (Finset.mem_insert_of_mem hk) (fun e => hj (e ▸ hk)) hx hz

theorem Family.rest (a : Family I (insert j F) P r snc inv) (hj : j ∉ F)
    (b : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion b.val]
    (hb : range b.val.base = (P j)ᶜ) :
    Family (extendIdeal b I) F (fun k => b.val.base ⁻¹' P k) r snc inv := by
  constructor
  · rw [extend_support,a.support,Finset.set_biUnion_insert]
    ext x
    have h : b.val.base x ∉ P j := hb.le ⟨x,rfl⟩
    simp only [mem_preimage,mem_union,h,false_or,mem_iUnion]
  · intro k hk
    exact analytic_preimage (a.analytic k (Finset.mem_insert_of_mem hk)) b
  intro k hk
  obtain ⟨T,i,hi,hs,he,h⟩ := a.piece k (Finset.mem_insert_of_mem hk)
  have hji := he j (Finset.mem_insert_self _ _) (fun e => hj (e.symm ▸ hk))
  obtain ⟨l,hl,eq⟩ := sub_open i b (hji.trans hb.ge)
  refine ⟨T,l,hl,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := hs hy
    exact ⟨x,(embedding b).injective ((map_comp _ _ eq x).trans hx)⟩
  · rintro z hz hzk _ ⟨x,rfl⟩
    have hh : b.val.base (l.val.base x) ∈ range i.val.base := ⟨x,(map_comp _ _ eq x).symm⟩
    exact he z (Finset.mem_insert_of_mem hz) hzk hh
  rwa [← extend_comp,eq]

theorem outside_side (a : Disjoint W Z) (h : AnalyticSubset R W) :
    Side (inclusion R (outside h)) Z W := by
  constructor
  · rw [OpenLift.incl_range]
    exact fun _ hz => Set.disjoint_left.mp a.symm hz
  rw [OpenLift.incl_range]
  exact subset_rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
