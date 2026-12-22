module

public import ANNS.ChapterIII.SyncSharedOmit

/-! # ANNS III.2.71–72. A single morphism over every retained common open -/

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

/-- The restrictions of compared histories over an open retained on both
sides are represented by a single morphism, with full inverse images. -/
theorem Together.shared (v : Together a r s) (x : Retains r K) (y : Retains s E)
    (f : w.FitsIn K E) (p : a.relates w.left w.right) : Nonempty (w.Above π ρ) := by
  induction v with
  | apart v u => exact apart_shared v u x y f p
  | @apartRev _ _ _ _ _ _ _ _ a _ _ u v =>
    obtain ⟨d⟩ := apart_shared (a := a.flip) u v y x f.flip p
    exact ⟨d.flip⟩
  | blow b c v => exact SharedOpen.blow b c (v p)
  | comp _ _ ih it =>
    obtain ⟨d⟩ := ih x.1 y.1 f p
    obtain ⟨e⟩ := it x.2 y.2 (d.fits f) (d.carry p)
    exact ⟨d.comp e⟩
  | first v _ ih =>
    obtain ⟨d⟩ := v.shared x.1 (w := w) f.1 p
    obtain ⟨e⟩ := ih x.2 y (f.left d) (d.carry_left p)
    exact ⟨d.appendLeft e⟩
  | second v _ ih =>
    obtain ⟨d⟩ := v.shared_right y.1 (w := w) f.2 p
    obtain ⟨e⟩ := ih x y.2 (f.right d) (d.carry_right p)
    exact ⟨d.appendRight e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
