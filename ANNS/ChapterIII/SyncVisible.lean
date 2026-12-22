module

public import ANNS.ChapterIII.SyncEventImage

/-! # ANNS III.2.71–72. Restricting the list of centers to an open subspace -/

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

namespace Event

def view (i : G ⟶ R) (α : List (Event R)) :=
  α.filter fun a => decide (visible i a)

theorem view_append (i : G ⟶ R) (α γ : List (Event R)) :
    view i (α ++ γ) = view i α ++ view i γ :=
  List.filter_append _ _

theorem view_under (v : w.Above π ρ) (γ : List (Event T)) :
    view w.left (γ.map (under π)) = (view v.upper.left γ).map (under π) := by
  induction γ with
  | nil => rfl
  | cons a l ih =>
    unfold view at *
    by_cases e : visible v.upper.left a
    · simp only [List.map_cons,List.filter_cons,visible_above v,e,decide_true,ite_true,ih]
    · simp only [List.map_cons,List.filter_cons,visible_above v,e,decide_false,
        Bool.false_eq_true,ite_false,ih]

theorem mem_view : a₀ ∈ view i α ↔ a₀ ∈ α ∧ visible i a₀ := by
  simp [view]

end Event

theorem Within.support (v : Within r Z) :
    ∀ a ∈ events r, a.support ⊆ Z := by
  induction r with
  | chart i => simp [events]
  | blow b =>
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    rw [Event.first_support]
    exact v
  | comp r t ih it =>
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact ih v.1 _ h
    obtain ⟨e,l,rfl⟩ := List.mem_map.mp h
    rw [Event.under_support]
    exact image_subset_iff.mpr (it v.2 e l)

theorem Within.empty_view (v : Within r Z) (e : i.val.base ⁻¹' Z = ∅) :
    Event.view i (events r) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a t
  obtain ⟨h,x,hx⟩ := Event.mem_view.mp t
  have b : x ∈ i.val.base ⁻¹' Z := v.support a h hx
  rw [e] at b
  exact notMem_empty _ b

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
