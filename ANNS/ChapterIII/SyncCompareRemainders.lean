module

public import ANNS.ChapterIII.SyncCoincide

/-! # ANNS III.2.71–72. Determination of an intermediate projection from the remaining centers -/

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
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}

namespace Passage

variable [LocallyRingedSpace.IsOpenImmersion i.val] {x : Vertex R} {ys₀ : List (Event R)} {I J₀ : Set R.space}

/-- If there is a next visible blowup, compare its pre-blowup spaces.
Otherwise use the comparison of the endpoints. -/
theorem compare (a : Passage K Z u v as₀) (b : Passage I J₀ w₀ x bs₀)
    (h : range i.val.base ⊆ K) (l : range i.val.base ⊆ I)
    (t : Coincide i v.proj x.proj)
    (e : List.Forall₂ (Event.Agrees (SharedOpen.diagonal i))
      (Event.view i as₀) (Event.view i bs₀)) : Coincide i u.proj w₀.proj := by
  cases g : Event.view i as₀ with
  | nil =>
    cases f : Event.view i bs₀ with
    | nil => exact ((a.unchanged h g).trans t).trans (b.unchanged l f).symm
    | cons => rw [g,f] at e; cases e
  | cons c p =>
    cases f : Event.view i bs₀ with
    | nil => rw [g,f] at e; cases e
    | cons d q =>
      rw [g,f,List.forall₂_cons] at e
      have s : Coincide i c.proj d.proj := ⟨e.1.choose⟩
      exact ((a.skip_to_center h g).trans s).trans (b.skip_to_center l f).symm

theorem compare_after (a : Passage K Z u v (as₀ ++ cs₀))
    (b : Passage I J₀ w₀ x (bs₀ ++ ys₀)) (h : range i.val.base ⊆ K)
    (l : range i.val.base ⊆ I) (t : Coincide i v.proj x.proj)
    (e : List.Forall₂ (Event.Agrees (SharedOpen.diagonal i))
      (Event.view i cs₀) (Event.view i ys₀)) :
    Coincide i (boundaryVertex v cs₀).proj (boundaryVertex x ys₀).proj :=
  a.split.2.compare b.split.2 h l t e

end Passage

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
