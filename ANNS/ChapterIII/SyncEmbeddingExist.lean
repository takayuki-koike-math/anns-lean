module

public import ANNS.ChapterIII.SyncDescentRealize

/-! # ANNS III.2.71–72. Comparable reductions of embedding dimension on arbitrary compacta -/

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

/-- The starting compact set need not have a single ambient chart.
The reduced target may have singularities. -/
theorem drop_embedding (h : IsComplexSpace P) (hr : Reduced P) (c : IsCompact I)
    (b : LocalBound P I (n+1)) :
    ∃ (U : LocRingSpC) (φ : U ⟶ P), EmbeddingDrop n φ I ∧ IsComplexSpace U ∧
      Reduced U ∧ IsCompact (φ.val.base ⁻¹' I) := by
  obtain ⟨R,A,p,K,a⟩ := CompactPart.start h hr c b
  obtain ⟨X,j,q,hj,t,_,g,w⟩ := SheetPresentation.restrict_target a
  let α : SheetPresentation n R X := ⟨A,q,w.size,w.sheets,g⟩
  obtain ⟨U,φ,T,π,k,r,d,δ,x,v,f,e,s⟩ := α.run w
  exact ⟨U,φ ≫ j,⟨R,T,π,k,r,d,X,j,φ,α,δ,hj,t,rfl,x,v⟩,f,e,s⟩

theorem two_drops (h : IsComplexSpace P) (hr : Reduced P) (c : IsCompact I)
    (b : LocalBound P I (n+1))
    (h' : IsComplexSpace Q) (hr' : Reduced Q) (c' : IsCompact J₀)
    (b' : LocalBound Q J₀ (n+1)) :
    ∃ (U V : LocRingSpC) (φ : U ⟶ P) (ψ : V ⟶ Q),
      EmbeddingDrop n φ I ∧ EmbeddingDrop n ψ J₀ ∧
      (∀ z : SharedOpen P Q, z.FitsIn I J₀ → Nonempty (z.Above φ ψ)) ∧
      LocalBound U (φ.val.base ⁻¹' I) n ∧ LocalBound V (ψ.val.base ⁻¹' J₀) n := by
  obtain ⟨U,φ,x,_⟩ := drop_embedding h hr c b
  obtain ⟨V,ψ,y,_⟩ := drop_embedding h' hr' c' b'
  exact ⟨U,V,φ,ψ,x,y,fun _ => x.compare y,x.bound _,y.bound _⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
