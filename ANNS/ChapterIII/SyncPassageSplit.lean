module

public import ANNS.ChapterIII.SyncPassageRoute

/-! # ANNS III.2.71–72. Canonical intermediate projections at cuts -/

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
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}

/-- At a cut choose the space immediately before the first remaining
center. After the last center use the terminal projection itself. -/
def boundaryVertex (v : Vertex R) : List (Event R) → Vertex R
  | [] => v
  | a :: _ => a.before

namespace Passage

theorem begin_at (a : Passage K Z u v as₀) :
    Jump K u (boundaryVertex v as₀) ∧ Passage K Z (boundaryVertex v as₀) v as₀ := by
  cases a with
  | done j => exact ⟨j,.refl _ _ _⟩
  | more j h t => exact ⟨j,.more (.refl _ _) h t⟩

theorem split (a : Passage K Z u v (as₀ ++ bs₀)) :
    Passage K Z u (boundaryVertex v bs₀) as₀ ∧ Passage K Z (boundaryVertex v bs₀) v bs₀ := by
  induction as₀ generalizing u with
  | nil => exact ⟨.done a.begin_at.1,a.begin_at.2⟩
  | cons b l ih =>
    rw [List.cons_append] at a
    cases a with
    | more j h t =>
      obtain ⟨d,e⟩ := ih t
      exact ⟨.more j h d,e⟩

theorem to_center (a : Passage K Z u v (as₀ ++ a₀ :: bs₀)) :
    Passage K Z u a₀.before as₀ := a.split.1

theorem after_center (a : Passage K Z u v (as₀ ++ a₀ :: bs₀)) :
    Passage K Z a₀.after v bs₀ := by
  have b := a.split.2
  cases b with
  | more _ _ t => exact t

theorem interval (a : Passage K Z u v (as₀ ++ (bs₀ ++ cs₀))) :
    Passage K Z (boundaryVertex v (bs₀ ++ cs₀)) (boundaryVertex v cs₀) bs₀ :=
  a.split.2.split.1

theorem after_interval (a : Passage K Z u v (as₀ ++ a₀ :: (bs₀ ++ cs₀))) :
    Passage K Z a₀.after (boundaryVertex v cs₀) bs₀ :=
  a.after_center.split.1

theorem through_center (a : Passage K Z u v (as₀ ++ a₀ :: bs₀)) :
    Passage K Z u a₀.after (as₀ ++ [a₀]) := by
  have b := a.split.2
  cases b with
  | more j h t => exact a.to_center.append (.more j h (.refl _ _ _))

end Passage

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
