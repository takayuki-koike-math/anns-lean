module

public import ANNS.ChapterIII.SyncFamily
public import ANNS.ChapterIII.SyncTestAll

/-! # ANNS III.2.71–72. A common rule for mixing a finite list of jet tests on all manifolds -/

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
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
    {H₀ : ℕ → ℕ} {c₀ k₀ : ℕ} {x : R.space} {y : T.space}
    {M₁ : FiniteIdeal S} {N₁ : FiniteIdeal T}
variable {d₁ : ι → ℕ} {s₀ : Finset ι} {V₀ : ι → FiniteIdeal R} {W₀ : ι → FiniteIdeal S}

/-- The order of the successive two-term mixtures is fixed independently of
the manifold, presentation, and target. -/
structure Recipe (d₁ : ι → ℕ) (s₀ : Finset ι) where
  value : ∀ {R : LocRingSpC}, FiniteIdeal R → (ι → FiniteIdeal R) → FiniteIdeal R
  degree : ℕ
  builds : ∀ {R : LocRingSpC} {Γ : Comparisons R} {A : FiniteIdeal R} {V₀ : ι → FiniteIdeal R},
    IsComplexManifold R → Γ.Keeps A → Dense A.ideal.supportᶜ → (∀ i, Γ.Keeps (V₀ i)) →
      Mixture Γ A V₀ d₁ s₀ (value A V₀) degree
  matchesPair : ∀ {R S : LocRingSpC} {a : Pairs R S} {A : FiniteIdeal R} {B : FiniteIdeal S}
    {V₀ : ι → FiniteIdeal R} {W₀ : ι → FiniteIdeal S},
    a.Keeps A B → (∀ i, a.Keeps (V₀ i) (W₀ i)) → a.Keeps (value A V₀) (value B W₀)
  contains : ∀ {R : LocRingSpC} (A : FiniteIdeal R) (V₀ : ι → FiniteIdeal R)
    (x : R.space) (i : ι), i ∈ s₀ → (V₀ i).atPoint x ≤ ((value A V₀).atPoint x).radical

namespace Recipe

def start (d₁ : ι → ℕ) : Recipe d₁ ∅ where
  value A _ := A
  degree := 1
  builds _ a b _ := Mixture.start a b _ _
  matchesPair a _ := a
  contains _ _ _ _ e := (Finset.notMem_empty _ e).elim

theorem radical_mix (A M : FiniteIdeal R) (n m : ℕ) (x : R.space) :
    (A.atPoint x).radical ≤ ((A.mix n M m).atPoint x).radical ∧
    M.atPoint x ≤ ((A.mix n M m).atPoint x).radical := by
  rw [FiniteIdeal.mix,FiniteIdeal.sup_at,FiniteIdeal.pow_at,FiniteIdeal.pow_at]
  constructor
  · rintro a ⟨b,p⟩
    exact ⟨b*m,Submodule.mem_sup_left (by rw [pow_mul]; exact Ideal.pow_mem_pow p m)⟩
  · intro a p
    exact ⟨n,Submodule.mem_sup_right (Ideal.pow_mem_pow p n)⟩

end Recipe

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
