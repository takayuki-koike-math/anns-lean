module

public import ANNS.ChapterIII.SyncAxisStep

/-! # ANNS III.2.71–72. Synchronized resolution of marked ideals in arbitrary dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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

/-- There is no global dimension bound in either of these methods.
Two runs may use different dimension bounds on their respective targets. -/
def maximalMethod : Method := dimensionStep.bounded.window

def markedMethod : Method := dimensionStep.marked

theorem maximal_agrees : maximalMethod.Agrees maximalMethod :=
  dimensionStep.bounded_agrees.window

theorem maximal_solver : maximalMethod.AtMax ⊤ :=
  dimensionStep.all_dimensions

theorem marked_agrees : markedMethod.Agrees markedMethod :=
  dimensionStep.marked_agrees

theorem marked_solver : markedMethod.AtOrder ⊤ :=
  dimensionStep.all_dimensions.anyOrder

theorem marked_solve (g : Γ.Generated) (z : OrderedBoundary Γ α) (f : Γ.Keeps A)
    (hc : IsCompact K) (hn : 0 < n) (b : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    markedMethod.Solves Γ z.manifold α A n K :=
  dimensionStep.marked_solves g z f hc hn b

theorem marked_compare (v : markedMethod.Run α A n r) (w : markedMethod.Run β B n s)
    (hn : 0 < n) (p : Mutual a) (f : a.Keeps A B) (z : Rows a α β) :
    Together a r s :=
  marked_agrees.compare v w hn p f z

/-- Simultaneous marked resolution on two unrelated compact targets.
Only the initial ideals and ordered boundary labels have to correspond.
The self-comparison families may be chosen independently. -/
theorem synchronized_marked (g : Γ.Generated) (l : Δ.Generated)
    (z : OrderedBoundary Γ α) (w : OrderedBoundary Δ β) (f : Γ.Keeps A) (e : Δ.Keeps B)
    (hc : IsCompact K) (hd : IsCompact E) (hn : 0 < n)
    (u : ∀ x ∈ K, A.atPoint x ≠ ⊥) (v : ∀ y ∈ E, B.atPoint y ≠ ⊥)
    (p : Mutual a) (m : a.Keeps A B) (t : Rows a α β) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k)
      (L : LocRingSpC) (ρ : L ⟶ S) (j : ℕ) (s : Route ρ j),
      History Γ z.manifold (covered α) K r ∧ History Δ w.manifold (covered β) E s ∧
      r.Ends A n ∅ ∧ s.Ends B n ∅ ∧ Together a r s := by
  obtain ⟨T,π,k,r,x,b⟩ := marked_solve g z f hc hn u
  obtain ⟨L,ρ,j,s,y,c⟩ := marked_solve l w e hd hn v
  exact ⟨T,π,k,r,L,ρ,j,s,b,c,x.ends,y.ends,marked_compare x y hn p m t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
