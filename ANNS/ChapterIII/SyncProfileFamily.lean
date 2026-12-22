module

public import ANNS.ChapterIII.SyncProfileInduction

/-! # ANNS III.2.71–72. Simultaneous strict lowering on arbitrary compact targets of a common ambient dimension -/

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

/-- All charts can be chosen before specifying any of the mutual comparisons.
The two ends of the comparison need not have the same worst profile. -/
theorem profile_family {I : Type*} (m : ℕ) (R : I → LocRingSpC)
    (Γ : ∀ i, Comparisons (R i)) (A : ∀ i, FiniteIdeal (R i))
    (K : ∀ i, Set (R i).space)
    (p : ∀ i, PresentationOfSize (A i) m) (g : ∀ i, (Γ i).Generated)
    (e : ∀ i, (Γ i).Keeps (A i)) (c : ∀ i, IsCompact (K i)) :
    ∃ (T : I → LocRingSpC) (π : ∀ i, T i ⟶ R i) (k : I → ℕ)
      (r : ∀ i, Route (π i) (k i)) (C : ∀ i, FiniteIdeal (T i)),
      (∀ i, Retains (r i) (K i) ∧ (r i).Invariant (Γ i) ∧
        ProperPath (r i) (A i) (C i) ∧ PresentationOfSize (C i) m ∧
        locus (C i).ideal 2 = ∅) ∧
      ∀ (i j : I) (a : Pairs (R i) (R j)), Mutual a → a.Keeps (A i) (A j) →
        Together a (r i) (r j) ∧ (a.carry (π i) (π j)).Keeps (C i) (C j) := by
  have h := fun i => solve_profile (p i) (g i) (e i) (c i)
  unfold ProfileSolves at h
  choose T π k r C d x v w using h
  refine ⟨T,π,k,r,C,fun i => ⟨v i,w i,(x i).proper,(x i).proper.space (p i),(x i).clear⟩,?_⟩
  intro i j a t f
  have z := (x i).compare (x j) (p i) (p j) t f
  exact ⟨z,z.proper t.forward (p i) (p j) f (x i).proper (x j).proper⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
