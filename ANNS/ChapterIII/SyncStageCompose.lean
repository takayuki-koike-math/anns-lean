module

public import ANNS.ChapterIII.SyncStageOrder

/-! # ANNS III.2.71–72. Composing the comparisons without changing the order of centers -/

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
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {σ : L ⟶ R} {q₁ : J ⟶ G} {D₁ : Set T.space} {E₁ : Set L.space}
variable {a₀ : Event R} {b₀ : Event S} {a₁ : Event T} {b₁ : Event L}
    {α : List (Event R)} {β : List (Event S)} {γ : List (Event T)} {δ : List (Event L)}

theorem Event.view_right (v : w.Above π ρ) (δ : List (Event L)) :
    view w.right (δ.map (under ρ)) = (view v.upper.right δ).map (under ρ) :=
  view_under v.flip δ

namespace Stagewise

theorem comp (x : Stagewise w r s) (v : w.Above π ρ)
    (y : Stagewise v.upper r₁ s₁) : Stagewise w (r.comp r₁) (s.comp s₁) := by
  rw [Stagewise,events,events,Event.view_append,Event.view_append,
    Event.view_under v,Event.view_right v]
  exact Event.agrees_append x (Event.agrees_under v y)

theorem first (x : Event.view w.left (events r) = []) (v : w.Above π (𝟙 S))
    (y : Stagewise v.upper r₁ s) : Stagewise w (r.comp r₁) s := by
  have t := Event.agrees_under v y
  have l : Event.under (𝟙 S) = id := funext Event.under_id
  rw [l,List.map_id] at t
  rw [Stagewise,events,Event.view_append,Event.view_under v,x,List.nil_append]
  have h : Event.view v.upper.right (events s) = Event.view w.right (events s) := by
    have a := Event.view_right v (events s)
    rw [l,List.map_id,List.map_id] at a
    exact a.symm
  rw [h] at t
  exact t

theorem second (x : Event.view w.right (events s) = []) (v : w.Above (𝟙 R) ρ)
    (y : Stagewise v.upper r s₁) : Stagewise w r (s.comp s₁) :=
  (first x v.flip y.flip).flip

theorem length (x : Stagewise w r s) :
    (Event.view w.left (events r)).length = (Event.view w.right (events s)).length :=
  List.Forall₂.length_eq x

end Stagewise

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
