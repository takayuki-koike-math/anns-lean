module

public import ANNS.ChapterIII.SyncGlobalPrincipal

/-! # ANNS III.2.71–72. Global locally finite principalization and the effective divisor formula -/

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

theorem global_principalization (h : IsComplexManifold R)
    (f : LocallyFinitelyGenerated A₀.asModule) (u : NonzeroOnComponents A₀) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification A₀ π :=
  principalize (A := ⟨A₀,f⟩) h (u.dense h f)

theorem theorem_2_71_global (h : IsComplexManifold R)
    (f : A₀.IsCoherent) (u : NonzeroOnComponents A₀) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (a : LogModification A₀ π),
      ∃! D : Cartier.Divisor G, (∃ hD : Effective D, extendIdeal π A₀ = Twist.ideal hD) ∧
        HasSNC (toWeil a.smooth D) := by
  obtain ⟨G,π,a⟩ := global_principalization h f.1 u
  exact ⟨G,π,a,a.formula⟩

theorem principal_after (b : Smoothing π) (f : A₀.IsCoherent)
    (w : A₀.support = singular R) :
    ∃ (N : LocRingSpC) (τ : N ⟶ T), LogModification (extendIdeal π A₀) τ := by
  have d : Dense (extendIdeal π A₀).supportᶜ := by
    rw [extend_support,w,← preimage_compl]
    exact b.modification.dense
  exact global_principalization b.smooth (extend_coherent π b.modification.source f).1
    (nonzero_of_dense b.smooth d)

theorem log_compose (v : ModificationByCenters π A₀.support)
    (b : LogModification (extendIdeal π A₀) τ) : LogModification A₀ (τ ≫ π) := by
  have t := b.toModificationByCenters
  rw [extend_support] at t
  have h := b.principal
  refine ⟨v.compose t,b.smooth,?_,?_⟩
  · rw [extend_comp]
    exact h.invertible
  have s := h.normal
  rw [extend_support] at s
  exact s

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
