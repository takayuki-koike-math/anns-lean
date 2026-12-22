module

public import ANNS.ChapterIII.SyncMarked

/-! # ANNS III.2.71–72. Simultaneous choices for arbitrary families of compact targets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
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
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}
variable {P₁ P₂ : Method} {α : List (Set R.space)} {β : List (Set S.space)}
    {w : List ι} {z : List σ} {Λ : Comparisons P}
open Dimension
open scoped ENat

/-- A simultaneous choice for every member of an arbitrary family.
The comparison family between any two members can be supplied *after*
choosing all the resolutions. No common dimensional bound is needed. -/
theorem marked_family {I : Type*} (R : I → LocRingSpC)
    (Γ : ∀ i, Comparisons (R i)) (α : ∀ i, List (Set (R i).space))
    (A : ∀ i, FiniteIdeal (R i)) (K : ∀ i, Set (R i).space)
    (g : ∀ i, (Γ i).Generated) (z : ∀ i, OrderedBoundary (Γ i) (α i))
    (f : ∀ i, (Γ i).Keeps (A i)) (hc : ∀ i, IsCompact (K i)) (hn : 0 < n)
    (u : ∀ i, ∀ x ∈ K i, (A i).atPoint x ≠ ⊥) :
    ∃ (T : I → LocRingSpC) (π : ∀ i, T i ⟶ R i) (k : I → ℕ)
      (r : ∀ i, Route (π i) (k i)),
      (∀ i, History (Γ i) (z i).manifold (covered (α i)) (K i) (r i)) ∧
      (∀ i, (r i).Ends (A i) n ∅) ∧
      ∀ (i j : I) (a : Pairs (R i) (R j)), Mutual a → a.Keeps (A i) (A j) →
        Rows a (α i) (α j) → Together a (r i) (r j) := by
  have b (i : I) : ∃ (T : LocRingSpC) (π : T ⟶ R i) (k : ℕ) (r : Route π k),
      markedMethod.Run (α i) (A i) n r ∧ History (Γ i) (z i).manifold (covered (α i)) (K i) r :=
    marked_solve (g i) (z i) (f i) (hc i) hn (u i)
  choose T π k r x y using b
  exact ⟨T,π,k,r,y,fun i => (x i).ends,
    fun i j _ p e l => marked_compare (x i) (x j) hn p e l⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
