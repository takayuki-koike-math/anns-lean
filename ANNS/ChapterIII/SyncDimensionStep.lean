module

public import ANNS.ChapterIII.SyncTogetherDescent

/-! # ANNS III.2.71–72. Histories eliminating one embedding dimension on a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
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

theorem ProfileChain.descend {d₁ d₂ : ℕ}
    (x : ProfileChain (n+1) d₁ α.ideal r α₁.ideal)
    (y : ProfileChain (n+1) d₂ β.ideal s β₁.ideal)
    (v : SheetDescent r φ α α₁ I) (u : SheetDescent s ψ β β₁ J₀)
    (f : z.FitsIn I J₀) : Nonempty (z.Above φ ψ) := by
  have h := sameIdeal.both α.ideal β.ideal
  have j : (sameIdeal α.ideal β.ideal).Keeps α.ideal β.ideal := sameIdeal.keeps _ _
  obtain ⟨e,_⟩ := (x.compare y α.size β.size h j).descend h j (α.initial β z) v u f
  exact ⟨e⟩

theorem SharedOpen.charts [LocallyRingedSpace.IsOpenImmersion φ.val]
    [LocallyRingedSpace.IsOpenImmersion ψ.val] (t : z.FitsIn I J₀)
    (u : I ⊆ range φ.val.base) (v : J₀ ⊆ range ψ.val.base) :
    Nonempty (z.Above φ ψ) := by
  obtain ⟨s⟩ := SharedOpen.factor z.left φ (t.1.trans u)
  obtain ⟨r⟩ := SharedOpen.factor z.right ψ (t.2.trans v)
  exact ⟨⟨_,𝟙 _,s,r⟩⟩

/-- First retain a neighborhood of the prescribed set, then descend a
profile chain. The initial chart and ambient realization are allowed to
depend on the set. -/
def EmbeddingDrop (n : ℕ) (φ : U ⟶ P) (I : Set P.space) : Prop :=
  ∃ (R T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (d : ℕ)
    (X : LocRingSpC) (j : X ⟶ P) (g : U ⟶ X)
    (α : SheetPresentation n R X) (α₁ : SheetPresentation n T U),
    LocallyRingedSpace.IsOpenImmersion j.val ∧ I ⊆ range j.val.base ∧ φ = g ≫ j ∧
      ProfileChain (n+1) d α.ideal r α₁.ideal ∧ SheetDescent r g α α₁ (j.val.base ⁻¹' I)

namespace EmbeddingDrop

theorem compare (v : EmbeddingDrop n φ I) (u : EmbeddingDrop n ψ J₀)
    (t : z.FitsIn I J₀) : Nonempty (z.Above φ ψ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hj,a,rfl,x,d⟩ := v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hl,b,rfl,y,e⟩ := u
  obtain ⟨o⟩ := SharedOpen.charts t a b
  obtain ⟨k⟩ := x.descend y d e (o.fits t)
  exact ⟨o.comp k⟩

theorem route (v : EmbeddingDrop n φ I) :
    ∃ (k : ℕ) (t : Route φ k), Retains t I ∧ Within t (large P n) := by
  obtain ⟨_,_,_,_,_,_,_,j,_,_,_,hj,a,rfl,_,d⟩ := v
  obtain ⟨t,r,u⟩ := d.route.1
  exact ⟨_,(Route.chart j).comp t,⟨a,r⟩,trivial,u.mono (large_preimage j n).ge⟩

theorem cleared (v : EmbeddingDrop n φ I) : large U n = ∅ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,β,_,_,_,x,_⟩ := v
  exact β.cleared x.clear

end EmbeddingDrop

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
