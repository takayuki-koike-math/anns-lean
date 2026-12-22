module

public import ANNS.ChapterIII.SyncSharedCarry

/-! # ANNS III.2.71–72. The full common open when either side omits its centers -/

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

theorem Detached.shared (v : Detached a r) (x : Retains r K)
    (u : range w.left.val.base ⊆ K) (p : a.relates w.left w.right) :
    Nonempty (w.Above π (𝟙 S)) := by
  induction r with
  | chart i => exact SharedOpen.chart_left (u.trans x)
  | blow b => exact SharedOpen.away b (v p)
  | comp r t ih it =>
    obtain ⟨d⟩ := ih v.1 x.1 u p
    obtain ⟨e⟩ := it v.2 x.2 (d.first.full.le.trans (preimage_mono u))
      (w := d.upper) (d.carry_left p)
    exact ⟨d.appendLeft e⟩

theorem Detached.shared_right (v : Detached a.flip s) (x : Retains s E)
    (u : range w.right.val.base ⊆ E) (p : a.relates w.left w.right) :
    Nonempty (w.Above (𝟙 R) ρ) := by
  obtain ⟨d⟩ := v.shared x (w := w.flip) u p
  exact ⟨d.flip⟩

theorem apart_shared (v : Detached a r) (u : Detached (a.left π).flip s)
    (x : Retains r K) (y : Retains s E) (f : w.FitsIn K E) (p : a.relates w.left w.right) :
    Nonempty (w.Above π ρ) := by
  obtain ⟨d⟩ := v.shared x (w := w) f.1 p
  obtain ⟨t⟩ := u.shared_right y (w := d.upper) (f.left d).2 (d.carry_left p)
  exact ⟨d.both t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
