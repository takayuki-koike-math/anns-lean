module

public import ANNS.ChapterIII.SyncVisible

/-! # ANNS III.2.71–72. Ordered correspondence of every center meeting the overlap -/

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

/-- The full projections to the two intermediate spaces and the centers
there must agree in the given order. The only omissions are stages
whose centers miss the specified common open. -/
def Stagewise (w : SharedOpen R S) (r : Route π k) (s : Route ρ l) : Prop :=
  List.Forall₂ (Event.Agrees w) (Event.view w.left (events r)) (Event.view w.right (events s))

namespace Event

theorem agrees_flip (h : List.Forall₂ (Agrees w) α β) : List.Forall₂ (Agrees w.flip) β α := by
  induction h with
  | nil => exact .nil
  | cons u _ ih => exact .cons u.flip ih

theorem agrees_append {x : List (Event R)} {y : List (Event S)}
    (h : List.Forall₂ (Agrees w) α β) (g : List.Forall₂ (Agrees w) x y) :
    List.Forall₂ (Agrees w) (α ++ x) (β ++ y) := by
  induction h with
  | nil => exact g
  | cons u _ ih => exact .cons u ih

theorem agrees_under (v : w.Above π ρ) (h : List.Forall₂ (Agrees v.upper) γ δ) :
    List.Forall₂ (Agrees w) (γ.map (under π)) (δ.map (under ρ)) := by
  induction h with
  | nil => exact .nil
  | cons u _ ih => exact .cons (u.under v) ih

end Event

namespace Stagewise

theorem flip (x : Stagewise w r s) : Stagewise w.flip s r := Event.agrees_flip x

theorem apart (x : Event.view w.left (events r) = []) (y : Event.view w.right (events s) = []) :
    Stagewise w r s := by
  rw [Stagewise,x,y]
  exact .nil

theorem charts (w : SharedOpen R S) (π : T ⟶ R) (ρ : L ⟶ S)
    [LocallyRingedSpace.IsOpenImmersion π.val] [LocallyRingedSpace.IsOpenImmersion ρ.val] :
    Stagewise w (.chart π) (.chart ρ) := .apart rfl rfl

theorem blow (b : Stage π Z) (c : Stage ρ W)
    (t : w.left.val.base ⁻¹' Z = w.right.val.base ⁻¹' W) : Stagewise w (.blow b) (.blow c) := by
  have a : Event.Agrees w (.first b) (.first c) := ⟨w.stay,t⟩
  rw [Stagewise,events,events,Event.view,Event.view]
  by_cases e : (w.right.val.base ⁻¹' W).Nonempty
  · simp only [List.filter_cons,Event.visible,Event.first_support,t,e,decide_true,ite_true,
      List.filter_nil]
    exact .cons a .nil
  · simp only [List.filter_cons,Event.visible,Event.first_support,t,e,decide_false,
      Bool.false_eq_true,ite_false,List.filter_nil]
    exact .nil

end Stagewise

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
