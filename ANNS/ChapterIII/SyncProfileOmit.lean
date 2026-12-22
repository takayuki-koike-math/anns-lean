module

public import ANNS.ChapterIII.SyncProfileChain

/-! # ANNS III.2.71–72. Omitting phases over charts with a strictly better profile -/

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

namespace Improvement

theorem omitted (v : Improvement m H₀ A r C) (w : Improvement m H₂ B s D)
    (l : Better H₂ H₀) (p : a.Generated) (j : a.Keeps A B) :
    Detached a r := by
  apply Band.missing v.run p j w.band.space.manifold
  intro y e
  have h := w.band.bound y
  rw [e] at h
  exact not_lt_of_ge h l

theorem disjoint (v : Improvement m H₀ A r C) (u : locus B.ideal 2 = ∅)
    (h : IsComplexManifold S) (p : a.Generated) (j : a.Keeps A B) : Detached a r := by
  apply Band.missing v.run p j h
  intro y e
  have q := (order_at h B y 1).mp ((congrFun e 1).trans v.high)
  rw [u] at q
  exact notMem_empty _ q

theorem agree (v : Improvement m H₀ A r C) (w : Improvement m H₀ B s D)
    (p : Mutual a) (j : a.Keeps A B) : Together a r s :=
  Band.compare v.run w.run p j

end Improvement

theorem Detached.proper_right (p : Detached a.flip s) (e : a.flip.Generated)
    (g : PresentationOfSize A m) (h : PresentationOfSize B n)
    (w : a.Keeps A B) (v : ProperPath s B D) :
    (a.right ρ).Keeps A D :=
  Pairs.Keeps.flip (p.proper e h g (Pairs.Keeps.flip w) v)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
