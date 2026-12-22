module

public import ANNS.ChapterIII.SyncEmbeddingCompare

/-! # ANNS III.2.71–72. Simultaneous finite smoothings near any family of compact sets -/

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
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {p : A.carrierSpace ⟶ P} {q₀ : B.carrierSpace ⟶ Q}
    {p₁ : A₁.carrierSpace ⟶ U} {q₁ : B₁.carrierSpace ⟶ V}
    {x : A.carrierSpace.space} {y : B.carrierSpace.space}
    {x₁ : A₁.carrierSpace.space} {y₁ : B₁.carrierSpace.space}
    {c : SharedOpen A.carrierSpace B.carrierSpace}
variable {α : SheetPresentation n R P} {β : SheetPresentation n S Q}
    {α₁ : SheetPresentation n T U} {β₁ : SheetPresentation n L V}
    {α₂ : SheetPresentation n N X} {β₂ : SheetPresentation n O Y}
    {I : Set P.space} {J₀ : Set Q.space}

/-- No bound on the embedding dimensions of the whole family is required.
Each member has its own finite number of stages. -/
theorem smoothing_family {ι : Type} (P : ι → LocRingSpC) (I : ∀ i, Set (P i).space)
    (h : ∀ i, IsComplexSpace (P i)) (hr : ∀ i, Reduced (P i)) (c : ∀ i, IsCompact (I i)) :
    ∃ (U : ι → LocRingSpC) (φ : ∀ i, U i ⟶ P i),
      (∀ i, IsComplexManifold (U i)) ∧
      (∀ i, ∃ (k : ℕ) (r : Route (φ i) k), Retains r (I i) ∧ Within r (singular (P i))) ∧
      ∀ i j (z : SharedOpen (P i) (P j)), z.FitsIn (I i) (I j) →
        Nonempty (z.Above (φ i) (φ j)) := by
  choose U φ n e using fun i => EmbeddingRun.compact (h i) (hr i) (c i)
  exact ⟨U,φ,fun i => (e i).route.1,fun i => (e i).route.2,
    fun i j _ f => (e i).compare (e j) f⟩

theorem smoothing_compacts (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : Compacts R.space → LocRingSpC) (π : ∀ k, T k ⟶ R),
      (∀ k, IsComplexManifold (T k)) ∧
      (∀ k, ∃ (d : ℕ) (r : Route (π k) d), Retains r (k : Set R.space) ∧ Within r (singular R)) ∧
      ∀ (k l : Compacts R.space) (z : SharedOpen R R),
        z.FitsIn k l → Nonempty (z.Above (π k) (π l)) :=
  smoothing_family (ι := Compacts R.space) (fun _ => R) (fun k => (k : Set R.space)) (fun _ => h) (fun _ => hr)
    (fun k => k.isCompact)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
