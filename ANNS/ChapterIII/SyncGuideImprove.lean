module

public import ANNS.ChapterIII.SyncGuideActive

/-! # ANNS III.2.71–72. Improvement for the strict transform without a target-dependent cutoff -/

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

namespace Band

variable (g₀ : r.Follow b.guide (markOf m H₀ k₀) N₁) (d₀ : PresentationOfSize C m)
    (s₀ : StrictData (A.pull π) C (r.exceptionalProduct b.space.manifold))
include g₀ d₀ s₀

theorem never_worse (y : T.space) : Samuel.AtLeast (ranks C y) H₀ := by
  obtain ⟨_,p,_⟩ := raw_follow g₀
  exact Marker.lower b.space d₀ b.marker p s₀ b.window (b.bound _)

theorem improves (u : H₀ 1 = 0) (c : y ∉ locus N₁.ideal (markOf m H₀ k₀)) :
    Better (ranks C y) H₀ := by
  by_cases l : ranks A (π.val.base y) = H₀
  · obtain ⟨_,p,t⟩ := raw_follow g₀
    exact Marker.improves b.space d₀ b.marker p s₀ b.window (b.bound _) u
      fun e => c ((t y l).mpr e)
  rw [(away g₀ d₀ s₀ l).2]
  exact Samuel.AtLeast.improve (b.bound _) l

theorem improves_all (u : H₀ 1 = 0) (e : locus N₁.ideal (markOf m H₀ k₀) = ∅) :
    ∀ y, Better (ranks C y) H₀ :=
  fun y => improves g₀ d₀ s₀ u (by rw [e]; exact notMem_empty y)

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
