module

public import ANNS.ChapterIII.SyncStageCompose

/-! # ANNS III.2.71–72. Invisible centers and one-sided histories -/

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

theorem Event.view_unchanged (v : w.Above π (𝟙 S)) (β : List (Event S)) :
    view v.upper.right β = view w.right β := by
  have a := view_right v β
  rw [show under (𝟙 S) = id from funext under_id,List.map_id,List.map_id] at a
  exact a.symm

theorem Event.empty_comp (v : w.Above π ρ) (u : view w.left (events r) = [])
    (t : view v.upper.left (events r₁) = []) : view w.left (events (r.comp r₁)) = [] := by
  rw [events,view_append,view_under v,u,t]
  rfl

theorem Event.empty_blow (b : Stage π Z) (e : i.val.base ⁻¹' Z = ∅) :
    view i (events (.blow b)) = [] :=
  Within.empty_view (r := .blow b) (Z := Z) Subset.rfl e

theorem Detached.hidden (v : Detached a r) (x : Retains r K)
    (u : range w.left.val.base ⊆ K) (p : a.relates w.left w.right) :
    Event.view w.left (events r) = [] := by
  induction r with
  | chart i => rfl
  | blow b => exact Event.empty_blow b (v p)
  | comp r t ih it =>
    obtain ⟨d⟩ := v.1.shared x.1 u p
    exact Event.empty_comp d (ih v.1 x.1 u p)
      (it v.2 x.2 (d.first.full.le.trans (preimage_mono u)) (w := d.upper) (d.carry_left p))

theorem stagewise_apart (v : Detached a r) (u : Detached (a.left π).flip s)
    (x : Retains r K) (y : Retains s E) (f : w.FitsIn K E) (p : a.relates w.left w.right) :
    Stagewise w r s := by
  obtain ⟨d⟩ := v.shared x (w := w) f.1 p
  apply Stagewise.apart (v.hidden x f.1 p)
  rw [← Event.view_unchanged d]
  exact u.hidden y (w := d.upper.flip) (f.left d).2 (d.carry_left p)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
