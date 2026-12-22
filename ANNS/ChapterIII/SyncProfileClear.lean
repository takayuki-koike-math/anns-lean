module

public import ANNS.ChapterIII.SyncProfileOmit

/-! # ANNS III.2.71–72. Every improvement is absent on the order-one charts -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
open Samuel MinimalAmbient ANNS.ChapterIII.ComplexTangent
open LocalCoordinates SurfaceDescent SurfaceDescent.Curve
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
    {H₀ : ℕ → ℕ} {c₀ k₀ : ℕ} {x : R.space} {y : T.space}
    {M₁ : FiniteIdeal S} {N₁ : FiniteIdeal T}
variable {b : Band A m H₀ k₀} {c : Band B m H₀ k₀}
    {ε : LocalRing T y} {E₁ F₁ : FiniteIdeal T}
variable {J₀ : FiniteIdeal R} {C₀ : FiniteIdeal T} {D₀ : FiniteIdeal L}
    {A₂ : FiniteIdeal N} {B₂ : FiniteIdeal Q}
variable {H₂ : ℕ → ℕ} {d₁ d₂ : ℕ}

theorem ProfileChain.detached (v : ProfileChain m d₁ A r C) (h : PresentationOfSize B n)
    (u : locus B.ideal 2 = ∅) (p : a.Generated) (j : a.Keeps A B) :
    Detached a r := by
  induction v with
  | stop => exact trivial
  | narrow i _ ih =>
    exact ⟨trivial,ih (Pairs.Generated.left_chart p i) (Pairs.Keeps.left j p i)⟩
  | improve x _ ih =>
    have l := x.disjoint u h.manifold p j
    exact ⟨l,ih (l.left p) (l.proper p x.band.space h j x.proper)⟩

def ProfilePair (m q : ℕ) :=
  ∀ {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S} {k l d₁ d₂ : ℕ}
      {r : Route π k} {s : Route ρ l} {a : Pairs R S}
      {A : FiniteIdeal R} {B : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L},
    ProfileChain m d₁ A r C → ProfileChain m d₂ B s D →
      PresentationOfSize A m → PresentationOfSize B m → Mutual a → a.Keeps A B →
      d₁ + d₂ = q → Together a r s

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
