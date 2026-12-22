module

public import ANNS.ChapterIII.SyncOrder

/-! # ANNS III.2.71–72. From ordered records to indexed boundary families and back -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}

/-- An enumeration allows us to pass between the indexed boundaries
used by the resolution algorithm and their ordered lists of labels. -/
structure Listing {ι : Type} (w : List ι) : Prop where
  nodup : w.Nodup
  full : ∀ i, i ∈ w

namespace Listing
variable {w : List ι}

theorem option (v : Listing w) : Listing (none :: w.map some) := by
  constructor
  · exact List.nodup_cons.mpr ⟨by simp,v.nodup.map (fun _ _ h => Option.some.inj h)⟩
  rintro (_|i)
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (v.full i))

theorem covered_eq [Fintype ι] (v : Listing w) (F : ι → Set R.space) :
    covered (w.map F) = selected F Finset.univ := by
  ext x
  constructor
  · intro h
    obtain ⟨Y,t,z⟩ := mem_iUnion₂.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
    exact ⟨i,Finset.mem_univ _,z⟩
  rintro ⟨i,_,z⟩
  exact mem_iUnion₂.mpr ⟨_,List.mem_map_of_mem (v.full i),z⟩

end Listing

def indices : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    (r : Route π k) → {ι : Type} → List ι → List (r.index ι)
  | _,_,_,_,@Route.chart _ _ _ _,_,w => w
  | _,_,_,_,@Route.blow _ _ _ _ _,_,w => none :: w.map some
  | _,_,_,_,@Route.comp _ _ _ _ _ _ _ r t,_,w => indices t (indices r w)

theorem Listing.indices_of {w : List ι} (v : Listing w) (r : Route π k) :
    Listing (indices r w) := by
  induction r generalizing ι with
  | chart i => exact v
  | blow b => exact v.option
  | comp r t ih it => exact it (ih v)

theorem record_map (r : Route π k) (F : ι → Set R.space) (w : List ι) :
    record r (w.map F) = (indices r w).map (r.family F) := by
  induction r generalizing ι with
  | chart i =>
    rw [record,indices,List.map_map]
    rfl
  | blow b =>
    rw [record,indices,List.map_cons,List.map_map,List.map_map]
    rfl
  | comp r t ih it =>
    rw [record,indices,ih,it,Route.family_comp]

theorem boundary_closed (h : Boundary F) (w : List ι) :
    ClosedRow (R := R) (w.map F) := by
  intro X u
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
  exact h.closed i

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
