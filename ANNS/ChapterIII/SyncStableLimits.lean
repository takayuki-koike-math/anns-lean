module

public import ANNS.ChapterIII.SyncCutLimits

/-! # ANNS III.2.71–72. Local stationarity at both kinds of order limits -/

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
variable {A₀ B₀ C₀ : LowerSet ℚ}
attribute [local instance] LocalBlowups.Chart.opened
variable {τ₀ : L ⟶ T} {p₁ : N ⟶ J}
    {x : AtCut D₀ atlas B₀ u} {y : AtCut D₀ atlas C₀ v}
variable {ι : Type*} {F₀ : ι → LowerSet ℚ} {U₀ : Opens R.space}

namespace AtCut

variable {levels : LowerSet ℚ → Vertex R}
    (valid : ∀ C, AtCut D₀ atlas C (levels C))

/-- Stationarity from below, directly on the full inverse images of
every relatively compact open set. -/
theorem increasing [Preorder ι] (f : Monotone F₀)
    (c : IsCompact (closure (U₀ : Set R.space))) :
    ∀ᶠ j in (atTop : Filter ι),
      IsoOver ((valid (F₀ j)).arrow (valid (⨆ i, F₀ i)) (le_iSup F₀ j))
        (preOpen (levels (F₀ j)).proj U₀) := by
  filter_upwards [Windows.gap_above D₀ atlas f c] with j h
  apply iso _ _ _ c
  exact fun t b g => (h t b g).mono_left subset_closure

/-- Stationarity from above. No condition on the presence or absence
of a last retained label is needed. -/
theorem decreasing [Preorder ι] (f : Antitone F₀)
    (c : IsCompact (closure (U₀ : Set R.space))) :
    ∀ᶠ j in (atTop : Filter ι),
      IsoOver ((valid (⨅ i, F₀ i)).arrow (valid (F₀ j)) (iInf_le F₀ j))
        (preOpen (levels (⨅ i, F₀ i)).proj U₀) := by
  filter_upwards [Windows.gap_below D₀ atlas f c] with j h
  apply iso _ _ _ c
  exact fun t b g => (h t b g).mono_left subset_closure

theorem finite_changes (c : IsCompact (closure (U₀ : Set R.space))) :
    ∃ s : Set ℚ, s.Finite ∧ ∀ (B C : LowerSet ℚ) (l : B ≤ C),
      (∀ t ∈ s, t ∈ C → t ∈ B) →
        IsoOver ((valid B).arrow (valid C) l) (preOpen (levels B).proj U₀) := by
  refine ⟨_,Windows.finite_labels D₀ atlas c,?_⟩
  intro B C l e
  apply iso _ _ _ c
  intro t b g
  exact Set.disjoint_left.mpr fun x hx hy => b (e t ⟨x,subset_closure hx,hy⟩ g)

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
