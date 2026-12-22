module

public import ANNS.ChapterIII.SyncDiagonal

/-! # ANNS III.2.71–72. Full inverse images on nested compact neighborhoods -/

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

theorem same_projection (s : Square C₀.incl C₀.proj π)
    (t : Square D₀.incl D₀.proj π) (h : C₀.region ≤ D₀.region) :
    C₀.Included D₀ := by
  have u : range s.lift.val.base ⊆ range t.lift.val.base := by
    rw [s.full,t.full]
    exact preimage_mono h
  obtain ⟨j,hj,e⟩ := sub_open s.lift t.lift u
  refine ⟨j,hj,?_,?_⟩
  · rw [LocalBlowups.Chart.map,LocalBlowups.Chart.map,← t.comm,← s.comm,
      ← Category.assoc,e]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change D₀.incl.val.base (D₀.proj.val.base (j.val.base x)) ∈ range C₀.incl.val.base
    rw [← t.point,map_comp _ _ e,s.point]
    exact ⟨_,rfl⟩
  intro hy
  have v : π.val.base (t.lift.val.base y) ∈ range C₀.incl.val.base := by
    rw [t.point]
    exact hy
  obtain ⟨x,hx⟩ := s.above v
  exact ⟨x,(embedding t.lift).injective ((map_comp _ _ e x).trans hx)⟩

theorem from_shared (s : Square C₀.incl C₀.proj π)
    (t : Square D₀.incl D₀.proj σ) (h : C₀.region ≤ D₀.region)
    (e : (SharedOpen.diagonal C₀.incl).Above π σ) :
    C₀.Included D₀ := by
  obtain ⟨v⟩ := SharedOpen.exchange s e
  exact same_projection v t h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
