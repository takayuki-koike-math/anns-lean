module

public import ANNS.ChapterIII.SyncNear

/-! # ANNS III.2.71–72. Agreement between distinct choices of contact after homogenization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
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
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen

theorem Correspond.contact [Finite ι] [LocallyRingedSpace.IsOpenImmersion j₃.val]
    [LocallyRingedSpace.IsOpenImmersion j₄.val] {D₁ : ι → Set P.space} {D₂ : ι → Set Q.space}
    (v : Contact h A n (M₀.pull j₃)) (w : Contact h A n (N₀.pull j₄))
    (d : Boundary (augmented (M₀.pull j₃).ideal.support ℱ))
    (e : Boundary (augmented (N₀.pull j₄).ideal.support ℱ))
    (f : P₀.pull j₃ = A.homogenize h n) (g : Q₀.pull j₄ = A.homogenize h n)
    (p : inverse j₃ D₁ = ℱ) (q : inverse j₄ D₂ = ℱ) :
    Correspond (Pairs.matching P₀ Q₀ (augmented M₀.ideal.support D₁)
      (augmented N₀.ideal.support D₂)) h A n j₃ j₄ := by
  intro x hx
  obtain ⟨c⟩ := v.change w d e hx
  let _ := c.lOpen
  let _ := c.rOpen
  let _ := comp_open c.left j₃
  let _ := comp_open c.right j₄
  refine ⟨c.closePair,?_⟩
  change (Pairs.matching P₀ Q₀ (augmented M₀.ideal.support D₁)
    (augmented N₀.ideal.support D₂)).relates (c.left ≫ j₃) (c.right ≫ j₄)
  apply Pairs.matching_pair
  · rw [FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,f,g,c.first]
  rw [inverse_augmented,inverse_augmented,← FiniteIdeal.support_pull,
    ← FiniteIdeal.support_pull,FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,c.equation]
  have l : inverse (c.left ≫ j₃) D₁ = inverse (c.right ≫ j₄) D₂ := by
    change inverse c.left (inverse j₃ D₁) = inverse c.right (inverse j₄ D₂)
    rw [p,q,c.labels]
  rw [l]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
