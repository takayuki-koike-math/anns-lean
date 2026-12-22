module

public import ANNS.ChapterIII.SyncGuideImprove

/-! # ANNS III.2.71–72. Comparison for equal profiles and omission over better charts -/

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

abbrev Run (b : Band A m H₀ k₀) (r : Route π k) :=
  markedMethod.Run [] b.guide (markOf m H₀ k₀) r

theorem compare (v : b.Run r) (w : c.Run s) (p : Mutual a) (j : a.Keeps A B) :
    Together a r s :=
  marked_compare v w b.mark_pos p (b.paired_guide c j) .nil

theorem original (b : Band A m H₀ k₀) (q : x ∈ locus b.guide.ideal (markOf m H₀ k₀)) :
    ranks A x = H₀ := by
  apply b.supported
  rw [← locus_one]
  exact locus_anti b.guide.ideal b.mark_pos q

theorem missing (v : b.Run r) (p : a.Generated) (j : a.Keeps A B)
    (h₁ : IsComplexManifold S) (w : ∀ y, ranks B y ≠ H₀) :
    Detached a r := by
  apply Method.Run.detached v p
  intro G i j₁ _ _ t
  rw [preimage_empty]
  exact eq_empty_iff_forall_notMem.mpr fun z hz => w (j₁.val.base z)
    ((paired_profile b.space.manifold h₁ j t z).symm.trans (b.original hz))

theorem uniform (v : b.Run r) (d₀ : PresentationOfSize C m)
    (s₀ : StrictData (A.pull π) C (r.exceptionalProduct b.space.manifold))
    (h₀ : H₀ 1 = 0) : ∀ y, Better (ranks C y) H₀ := by
  obtain ⟨N,q,t⟩ := v.ends
  exact improves_all q d₀ s₀ h₀ t

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
