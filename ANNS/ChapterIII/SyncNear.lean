module

public import ANNS.ChapterIII.SyncCommonMatch
public import ANNS.ChapterIII.MarkedOverContactInduction

/-! # ANNS III.2.71–72. Comparing two different target spaces through differential congruence -/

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
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen

/-- At each point of the marked locus, the two arrows to the
auxiliary spaces can be compared after a close change of coordinates. -/
def Correspond (b : Pairs P Q) (h : IsComplexManifold R) (A : FiniteIdeal R) (n : ℕ)
    (f : R ⟶ P) (g : R ⟶ Q) : Prop :=
  ∀ x ∈ locus A.ideal (n+1), ∃ c : ClosePair h A n x, b.relates (c.left ≫ f) (c.right ≫ g)

namespace Correspond

theorem flip (v : Correspond b h A n j₃ j₄) : Correspond b.flip h A n j₄ j₃ := by
  intro x hx
  obtain ⟨c,e⟩ := v x hx
  exact ⟨⟨c.space,c.right,c.left,c.center,c.rOpen,c.lOpen,c.rPoint,c.lPoint,
    c.nearRight,c.nearLeft⟩,e⟩

theorem lift (v : Correspond b h A n j₃ j₄) (u : r.Follow A (n+1) A₁)
    (l : r₃ ≫ φ = π ≫ j₃) (t : r₄ ≫ ψ = π ≫ j₄) :
    Correspond (b.carry φ ψ) (r.manifold h) A₁ n r₃ r₄ := by
  intro y hy
  obtain ⟨c,e⟩ := v _ (u.loci h hy)
  obtain ⟨c₁,j,e₁,f⟩ := c.sequence u hy
  refine ⟨c₁,?_⟩
  change b.relates ((c₁.left ≫ r₃) ≫ φ) ((c₁.right ≫ r₄) ≫ ψ)
  rw [Category.assoc,Category.assoc,l,t,← Category.assoc,← Category.assoc,e₁,f,
    Category.assoc,Category.assoc]
  exact b.precomp e j

theorem centers [LocallyRingedSpace.IsOpenImmersion j₃.val]
    [LocallyRingedSpace.IsOpenImmersion j₄.val]
    (v : Correspond b h A n j₃ j₄) (w : b.Fixed F H) (hx : x₀ ∈ locus A.ideal (n+1)) :
    j₃.val.base x₀ ∈ F ↔ j₄.val.base x₀ ∈ H := by
  obtain ⟨c,e⟩ := v x₀ hx
  let _ := comp_open c.left j₃
  let _ := comp_open c.right j₄
  have d := Set.ext_iff.mp (w e) c.center
  change j₃.val.base (c.left.val.base c.center) ∈ F ↔
    j₄.val.base (c.right.val.base c.center) ∈ H at d
  rwa [c.lPoint,c.rPoint] at d

end Correspond

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
