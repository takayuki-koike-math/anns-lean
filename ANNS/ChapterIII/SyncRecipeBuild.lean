module

public import ANNS.ChapterIII.SyncRecipe

/-! # ANNS III.2.71–72. Existence and preservation of the common mixture under paired charts -/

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

namespace Recipe

def add (b : Recipe d₁ s₀) (i : ι) (hi : i ∉ s₀) (v : 0 < d₁ i) :
    Recipe d₁ (insert i s₀) where
  value A V₀ := (b.value A V₀).mix b.degree (V₀ i) (d₁ i)
  degree := b.degree * d₁ i
  builds h a p g := (b.builds h a p g).insert h i hi (g i) v
  matchesPair a g := Pairs.Keeps.mix (b.matchesPair a g) (g i) _ _
  contains A V₀ x j t := by
    have y := radical_mix (b.value A V₀) (V₀ i) b.degree (d₁ i) x
    rcases Finset.mem_insert.mp t with rfl | e
    · exact y.2
    exact (b.contains A V₀ x j e).trans y.1

theorem exists_recipe (h : ∀ i, 0 < d₁ i) (s₀ : Finset ι) : Nonempty (Recipe d₁ s₀) := by
  induction s₀ using Finset.induction_on with
  | empty => exact ⟨start d₁⟩
  | @insert i s hi ih =>
    obtain ⟨b⟩ := ih
    exact ⟨b.add i hi (h i)⟩

end Recipe

theorem paired_test (h : IsComplexManifold R) (h₁ : IsComplexManifold S)
    (e : a.Keeps A B) (l : Tests H₀ k₀ c₀) :
    a.Keeps (testSheaf h A l) (testSheaf h₁ B l) := by
  intro G i j _ _ b
  let g := OpenRestriction.manifold i h
  rw [testSheaf,testSheaf,minorSheaf_pull h A i g,minorSheaf_pull h₁ B j g,e b]

abbrev JetRecipe (m : ℕ) (H₀ : ℕ → ℕ) (k₀ : ℕ) :=
  Recipe (mark : Tests H₀ k₀ (rowCount m k₀) → ℕ) Finset.univ

def recipe (m : ℕ) (H₀ : ℕ → ℕ) (k₀ : ℕ) : JetRecipe m H₀ k₀ :=
  Classical.choice (Recipe.exists_recipe mark_pos _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
