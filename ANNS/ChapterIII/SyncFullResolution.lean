module

public import ANNS.ChapterIII.SyncDesingularization

/-! # ANNS III.2.71–72. One map with full restrictions and finite factorizations where required -/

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

theorem singular_square (b : LogModification (singularIdeal R) π)
    {q : J ⟶ G} [LocallyRingedSpace.IsOpenImmersion i.val]
    (v : Square i q π) (k : IsCompact (closure (range i.val.base))) :
    LogResolution (singularIdeal G) q := by
  have s := b.on_square v k
  rwa [singular_ideal_pull] at s

theorem resolution_on_opens (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Desingularization π ∧ IsProperMap π.val.base ∧ Function.Surjective π.val.base ∧
      (extendIdeal π (singularIdeal R)).support = π.val.base ⁻¹' singular R ∧
      (∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
        ∃ (J : LocRingSpC) (q : J ⟶ R.restrict U), Nonempty (Square (inclusion R U) q π) ∧
          LogResolution (singularIdeal (R.restrict U)) q) ∧
      (IsCompact (singular R) → LogResolution (singularIdeal R) π) := by
  obtain ⟨T,π,b,v⟩ := global_log_resolution h hr
  refine ⟨T,π,v,v.modification.proper,v.modification.onto,?_,?_,?_⟩
  · rw [extend_support,singular_support h]
  · intro U c
    obtain ⟨J,q,⟨d⟩⟩ := inverse_image (inclusion R U) π
    exact ⟨J,q,⟨d⟩,singular_square b d (by rwa [OpenLift.incl_range])⟩
  intro c
  exact b.compact (by rwa [singular_support h])

theorem finite_log_of_compact_singular (h : IsComplexSpace R) (hr : Reduced R)
    (c : IsCompact (singular R)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogResolution (singularIdeal R) π ∧
      Desingularization π ∧ ∃ k, Steps π (singular R) k := by
  obtain ⟨G,π,a,b⟩ := global_log_resolution h hr
  exact ⟨G,π,a.compact (by rwa [singular_support h]),b,b.factored.compact c⟩

theorem finite_log_of_compact (h : IsComplexSpace R) (hr : Reduced R)
    [CompactSpace R.space] :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogResolution (singularIdeal R) π ∧
      Desingularization π ∧ ∃ k, Steps π (singular R) k :=
  finite_log_of_compact_singular h hr (singular_closed R).isCompact

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
