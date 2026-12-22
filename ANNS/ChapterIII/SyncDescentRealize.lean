module

public import ANNS.ChapterIII.SyncDescentBlow

/-! # ANNS III.2.71–72. Existence of descended histories over any finite compact presentation -/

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

theorem SheetPresentation.realize (u : Cover Γ α.ideal n K α.proj I)
    (x : ProperPath r α.ideal A₁) (v : Retains r K) (e : r.Invariant Γ) :
    ∃ (U : LocRingSpC) (φ : U ⟶ P) (δ : SheetPresentation n T U),
      δ.ideal = A₁ ∧ SheetDescent r φ α δ I ∧
      Cover (Γ.carry π) δ.ideal n (π.val.base ⁻¹' K) δ.proj (φ.val.base ⁻¹' I) := by
  induction r generalizing P with
  | chart i =>
    obtain rfl := show A₁ = α.ideal.pull i from x
    exact α.chart u i v
  | blow b =>
    obtain ⟨h,rfl⟩ := x
    exact α.blow u b h e
  | comp r t ih it =>
    obtain ⟨C,p,q⟩ := x
    obtain ⟨V,ψ,β,rfl,a,c⟩ := ih u p v.1 e.1
    obtain ⟨U,φ,δ,d,y,h⟩ := it c q v.2 e.2
    rw [← Comparisons.carry_comp]
    exact ⟨U,φ ≫ ψ,δ,d,a.comp y,h⟩

theorem SheetPresentation.run (u : Cover Γ α.ideal n K α.proj I) :
    ∃ (U : LocRingSpC) (φ : U ⟶ P)
      (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (d : ℕ)
      (δ : SheetPresentation n T U), ProfileChain (n+1) d α.ideal r δ.ideal ∧
        SheetDescent r φ α δ I ∧ IsComplexSpace U ∧ Reduced U ∧ IsCompact (φ.val.base ⁻¹' I) := by
  obtain ⟨T,π,k,r,C,d,a,s,t⟩ := solve_profile u.size u.generated u.keeps u.compact
  obtain ⟨U,φ,δ,rfl,l,q⟩ := α.realize u a.proper s t
  exact ⟨U,φ,T,π,k,r,d,δ,a,l,q.target,q.reduced,q.subsetCompact⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
