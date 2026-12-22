module

public import ANNS.ChapterIII.SyncMutual

/-! # ANNS III.2.71–72. Comparison and existence for families of controlled resolutions -/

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
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}

/-- A rule for recognizing allowable choices of finite sequences. The
predicate contains no target compact set and no auxiliary symmetries. -/
structure Method where
  accepts : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → List (Set R.space) →
    FiniteIdeal R → ℕ → Route π k → Prop

namespace Method

variable {P₁ P₂ : Method}

/-- A sequence of this kind whose controlled transform has been
cleared on its whole final space. -/
structure Run (P₁ : Method) (α : List (Set R.space)) (A : FiniteIdeal R)
    (m : ℕ) (r : Route π k) : Prop where
  manifold : IsComplexManifold R
  ends : r.Ends A m ∅
  rule : P₁.accepts α A m r

/-- Existence with symmetries, admissibility for the original boundary
and preservation of the target through every chart. -/
def Solves (P₁ : Method) (Γ : Comparisons R) (h : IsComplexManifold R)
    (α : List (Set R.space)) (A : FiniteIdeal R) (m : ℕ) (K : Set R.space) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
    P₁.Run α A m r ∧ History Γ h (covered α) K r

/-- This binary form allows, in particular, different local dimension
bounds to be used on the two sides of the comparison. -/
structure Agrees (P₁ P₂ : Method) : Prop where
  compare : ∀ {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S} {k l m : ℕ}
    {α : List (Set R.space)} {β : List (Set S.space)} {A : FiniteIdeal R} {B : FiniteIdeal S}
    {r : Route π k} {s : Route ρ l} {a : Pairs R S}, P₁.Run α A m r → P₂.Run β B m s →
    0 < m → Mutual a → a.Keeps A B → Rows a α β → Together a r s

theorem Agrees.symm (v : P₁.Agrees P₂) : P₂.Agrees P₁ := by
  constructor
  intro R S T L π ρ k l m α β A B r s a x y hm p f e
  exact (v.compare y x hm p.flip f.flip e.flip).flip

theorem Run.detached (x : P₁.Run α A m r) (p : a.Generated)
    (t : a.Fixed (locus A.ideal m) ∅) : Detached a r := by
  obtain ⟨D,u,_⟩ := x.ends
  exact detached_locus x.manifold u p t

theorem Solves.mono (v : P₁.Solves Γ h α A m K) (u : Z ⊆ K) :
    P₁.Solves Γ h α A m Z := by
  obtain ⟨T,π,k,r,x,b⟩ := v
  exact ⟨T,π,k,r,x,b.mono (Subset.refl _) u⟩

end Method

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
