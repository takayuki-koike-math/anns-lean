module

public import ANNS.ChapterIII.SyncLevels

/-! # ANNS III.2.71–72. Two-sided transport between open presentations -/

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
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}

/-- Every comparison used on either side factors through a common open
chart when the other projection is a route. -/
structure Mutual (a : Pairs R S) : Prop where
  forward : a.Generated
  backward : a.flip.Generated

namespace Mutual

theorem flip (e : Mutual a) : Mutual a.flip := ⟨e.backward,e.forward⟩

theorem charts (e : Mutual a) (π : T ⟶ R) (ρ : L ⟶ S)
    [LocallyRingedSpace.IsOpenImmersion π.val] [LocallyRingedSpace.IsOpenImmersion ρ.val] :
    Mutual (a.carry π ρ) :=
  ⟨Pairs.Generated.chart e.forward π ρ,Pairs.Generated.chart e.backward ρ π⟩

theorem carry (e : Mutual a) (h : IsComplexManifold R) (y : IsComplexManifold S)
    (x : Together a r s) : Mutual (a.carry π ρ) :=
  ⟨x.generated e.forward y,x.flip.generated e.backward h⟩

theorem left (e : Mutual a) (v : Detached a r) : Mutual (a.left π) :=
  ⟨v.left e.forward,Detached.right (a := a.flip) v e.backward⟩

theorem right (e : Mutual a) (v : Detached a.flip s) : Mutual (a.right ρ) :=
  ⟨Detached.right v e.forward,v.left e.backward⟩

end Mutual

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
