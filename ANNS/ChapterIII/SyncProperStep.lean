module

public import ANNS.ChapterIII.SyncProperAdvance

/-! # ANNS III.2.71–72. Strict improvement on every chart above a compact target -/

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

/-- The output ideal, admissible centers and strict progress are conclusions,
with no restriction on which compact target in the band is chosen. -/
theorem resolve (b : Band A m H₀ k₀) (g : Γ.Generated) (e : Γ.Keeps A)
    (v : IsCompact K) (u₀ : H₀ 1 = 0) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (C : FiniteIdeal T),
      b.Run r ∧ History Γ b.space.manifold ∅ K r ∧ ProperPath r A C ∧
      PresentationOfSize C m ∧ (Γ.carry π).Generated ∧ (Γ.carry π).Keeps C ∧
      IsCompact (π.val.base ⁻¹' K) ∧ ∀ y, Better (ranks C y) H₀ := by
  obtain ⟨T,π,k,r,p,t⟩ := b.solve g e v
  obtain ⟨C,u,q,l⟩ := output u₀ p
  rw [covered_nil] at t
  exact ⟨T,π,k,r,C,p,t,u,q,t.generated g,u.keeps g b.space.manifold e t.invariant,t.compact v,l⟩

theorem step_compare (v : b.Run r) (w : c.Run s) (p : Mutual a) (j : a.Keeps A B)
    (u : ProperPath r A C) (z : ProperPath s B D) :
    Together a r s ∧ (a.carry π ρ).Keeps C D := by
  have l := compare v w p j
  exact ⟨l,l.proper p.1 b.space c.space j u z⟩

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
