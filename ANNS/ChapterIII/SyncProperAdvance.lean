module

public import ANNS.ChapterIII.SyncProperCompare

/-! # ANNS III.2.71–72. Construction of all the successive reduced transforms along a marked resolution -/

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

namespace Band

/-- Carry both transforms through the same route. The prefix in the induction
records the original profile and the total exceptional product. -/
theorem advance (u₀ : H₀ 1 = 0) (w : t.Follow E₁ (markOf m H₀ k₀) A₂) :
    ∀ {π : T ⟶ R} {k : ℕ} {r : Route π k} {C : FiniteIdeal T},
      r.Follow b.guide (markOf m H₀ k₀) E₁ → ProperPath r A C →
        ∃ B : FiniteIdeal N, ProperPath t C B := by
  induction t with
  | chart i =>
    intro π k r C _ _
    exact ⟨_,.chart i⟩
  | blow v =>
    intro π k r C f p
    obtain ⟨e,rfl⟩ := w
    have d := p.space b.space
    have z := (centre_iff d.manifold E₁.finite v.smooth).mp e
    exact ⟨_,.blow v (z.trans (central f d (p.data b.space) u₀))⟩
  | comp t v ih it =>
    intro π k r C f p
    obtain ⟨D,l,s⟩ := w
    obtain ⟨F,a⟩ := ih l f p
    obtain ⟨G,c⟩ := it s (f.comp l) (p.comp a)
    exact ⟨G,a.comp c⟩

theorem path (u₀ : H₀ 1 = 0) (w : r.Follow b.guide (markOf m H₀ k₀) N₁) :
    ∃ C : FiniteIdeal T, ProperPath r A C := by
  have p : ProperPath (idle R) A A := (FiniteIdeal.pull_id A).symm
  exact advance (b := b) u₀ w (idle_follow _ _) p

theorem output (u₀ : H₀ 1 = 0) (w : b.Run r) :
    ∃ C : FiniteIdeal T, ProperPath r A C ∧ PresentationOfSize C m ∧
      ∀ y, Better (ranks C y) H₀ := by
  obtain ⟨_,q,_⟩ := w.ends
  obtain ⟨C,p⟩ := path u₀ q
  exact ⟨C,p,p.space b.space,uniform w (p.space b.space) (p.data b.space) u₀⟩

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
