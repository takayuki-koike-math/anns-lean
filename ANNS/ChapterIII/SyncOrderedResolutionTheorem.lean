module

public import ANNS.ChapterIII.SyncResolvedFamily

/-! # ANNS III.2.71–72. Desingularization by a locally finite ordered composite -/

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
variable {A₀ B₀ C₀ : LowerSet ℚ} {U₀ : Opens R.space} {t₀ : ℚ}
variable {s₀ : OrderedBlowups π Z}
variable {p₀ : N ⟶ J} {l₀ : List ℚ} {f₀ : Finset ℚ}

/-- ANNS III.2.72. There is one proper desingularization by a
locally finite, linearly ordered family of global blowups. The levels
include all cuts of the rational order. Each relatively compact open
sees a finite composite of precisely the stages with nonempty centers
over it. If the singular set is compact this holds on the entire space. -/
theorem theorem_2_72_ordered (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (s : OrderedBlowups π (singular R)),
      IsComplexManifold T ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Simple T (π.val.base ⁻¹' singular R) ∧ Principalized (singularIdeal R) π ∧
      (⋃ t, s.support t) = singular R ∧
      (∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
        (s.changes U).Finite ∧
        ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ ((U : Set R.space) ∩ s.support t).Nonempty) ∧
          ∃ (J : LocRingSpC) (q : J ⟶ R.restrict U),
            Nonempty (Square (inclusion R U) q π) ∧
            s.ChainAt (inclusion R U) (𝟙 _) q l ∧
            Steps q (singular (R.restrict U)) l.length ∧ LogResolution (singularIdeal (R.restrict U)) q) ∧
      (IsCompact (singular R) → LogResolution (singularIdeal R) π ∧
        ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (s.center t).Nonempty) ∧
          s.ChainAt (𝟙 R) (𝟙 R) π l ∧ Steps π (singular R) l.length) := by
  obtain ⟨T,π,⟨a⟩⟩ := ResolvedFamily.exists_family h hr
  have b := a.log.resolve
  exact ⟨T,π,a.order,b.smooth,b.modification,b.regular,b.normal,a.log.principal,a.covers,
    a.on_open,a.compact⟩

theorem finite_ordered_of_compact_singular (h : IsComplexSpace R) (hr : Reduced R)
    (c : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (s : OrderedBlowups π (singular R)),
      Desingularization π ∧ LogResolution (singularIdeal R) π ∧
        ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (s.center t).Nonempty) ∧
          s.ChainAt (𝟙 R) (𝟙 R) π l ∧ Steps π (singular R) l.length := by
  obtain ⟨T,π,⟨a⟩⟩ := ResolvedFamily.exists_family h hr
  exact ⟨T,π,a.order,a.log.resolve,a.compact c⟩

theorem finite_ordered_of_compact (h : IsComplexSpace R) (hr : Reduced R)
    [CompactSpace R.space] :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (s : OrderedBlowups π (singular R)),
      Desingularization π ∧ LogResolution (singularIdeal R) π ∧
        ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (s.center t).Nonempty) ∧
          s.ChainAt (𝟙 R) (𝟙 R) π l ∧ Steps π (singular R) l.length :=
  finite_ordered_of_compact_singular h hr (analytic_closed (SingularLocus.analytic h)).isCompact

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
