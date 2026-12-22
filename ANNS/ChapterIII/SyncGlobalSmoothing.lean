module

public import ANNS.ChapterIII.SyncMakeCharts

/-! # ANNS III.2.71–72. Locally finite resolution of arbitrary reduced complex spaces to smooth ones -/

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

/-- Simultaneous finite blowups over the interiors of *all* compact
subsets, with full restrictions of a single proper map. -/
theorem smoothing_atlas (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R)
      (M : Compacts R.space → LocalBlowups.Chart (singular R)),
      Smoothing π ∧ Restricts π M ∧ Compatible M ∧ Covers M ∧
      (∀ c, ((M c).region : Set R.space) = interior (c : Set R.space)) ∧
      (∀ c, (∃ k, Steps (M c).proj (singular (M c).base) k) ∧ IsComplexManifold (M c).top) := by
  obtain ⟨T,f,g,t,b⟩ := smoothing_compacts h hr
  obtain ⟨M,e,s⟩ := CompactCharts.build h hr (SingularLocus.analytic h) (dense_outside h hr) t b
  have a (i : Compacts R.space) : ∃ k, Steps (M i).proj (singular (M i).base) k := by
    rw [← SingularLocus.preimage_open (M i).incl]
    exact s i
  obtain ⟨G,π,u,d⟩ :=
    e.compatible.finite_smoothing h hr (e.covers h) (e.smooth g) a
  exact ⟨G,π,M,u,d,e.compatible,e.covers h,e.region,fun i => ⟨a i,e.smooth g i⟩⟩

theorem global_smoothing (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π := by
  obtain ⟨G,π,_,u,_⟩ := smoothing_atlas h hr
  exact ⟨G,π,u⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
