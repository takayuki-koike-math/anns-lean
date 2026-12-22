module

public import ANNS.ChapterIII.SyncGlobalLog

/-! # ANNS III.2.71–72. Global desingularization of an arbitrary reduced complex space -/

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
attribute [local instance] LocalBlowups.Chart.opened
variable {C₀ D₀ : LocalBlowups.Chart Z} {σ : L ⟶ R}
    {A₀ : DefiningIdeal R} {c₀ d₀ : Compacts R.space}
    {P₁ : Compacts R.space → LocRingSpC} {f₀ : ∀ c, P₁ c ⟶ R}
    {M₁ : Compacts R.space → LocalBlowups.Chart Z}

/-- The smoothing is fixed in advance. Refine it by principalizing
the pullback of the reduced singular ideal. -/
theorem refine_smoothing (b : Smoothing π) :
    ∃ (N : LocRingSpC) (τ : N ⟶ T),
      LogModification (extendIdeal π (singularIdeal R)) τ ∧
      LogModification (singularIdeal R) (τ ≫ π) ∧ Desingularization (τ ≫ π) := by
  have h := b.modification.target
  obtain ⟨N,τ,u⟩ := principal_after b (singular_coherent h) (singular_support h)
  have v : ModificationByCenters π (singularIdeal R).support := by
    rw [singular_support h]
    exact b.toModificationByCenters
  have e := log_compose v u
  exact ⟨N,τ,u,e,e.resolve⟩

/-- The intrinsic resolution and the SNC principalization hold for the
same proper modification, with no global bound on embedding dimension. -/
theorem global_log_resolution (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π := by
  obtain ⟨T,π,u⟩ := global_smoothing h hr
  obtain ⟨G,τ,_,e,v⟩ := refine_smoothing u
  exact ⟨G,τ ≫ π,e,v⟩

theorem global_desingularization (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Desingularization π := by
  obtain ⟨G,π,_,v⟩ := global_log_resolution h hr
  exact ⟨G,π,v⟩

/-- ANNS v1.2 III.2.72. Local finiteness is expressed by full inverse
images of all relatively compact open sets of the original space. -/
theorem theorem_2_72 (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R),
      IsComplexManifold G ∧ Modification.Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple G (π.val.base ⁻¹' singular R) ∧
      Principalized (singularIdeal R) π ∧ OnOpens π (singular R) ∧
      (IsCompact (singular R) → ∃ k, Steps π (singular R) k) := by
  obtain ⟨G,π,l,b⟩ := global_log_resolution h hr
  exact ⟨G,π,b.smooth,b.modification,b.regular,b.normal,l.principal,
    b.factored.on_opens,b.factored.compact⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
