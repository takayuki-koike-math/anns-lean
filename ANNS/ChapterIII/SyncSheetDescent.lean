module

public import ANNS.ChapterIII.SyncSheetBlow

/-! # ANNS III.2.71–72. Descent data on histories of ambient blowups and open restrictions -/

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

structure SheetChart (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (φ : U ⟶ P) (α : SheetPresentation n R P)
    (α₁ : SheetPresentation n T U) (I : Set P.space) : Prop where
  path : ProperPath (.chart π) α.ideal α₁.ideal
  immersion : LocallyRingedSpace.IsOpenImmersion φ.val
  retains : I ⊆ range φ.val.base
  motion : Nonempty (SheetMove π φ α.proj α₁.proj)

def SheetDescent {n : ℕ} : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → {P U : LocRingSpC} → (U ⟶ P) →
      SheetPresentation n R P → SheetPresentation n T U → Set P.space → Prop
  | _,_,_,_,@Route.chart _ _ i _,_,_,φ,α,β,I => SheetChart i φ α β I
  | _,_,_,_,@Route.blow _ _ _ _ b,_,_,φ,α,β,_ => ∃ F, SheetBlow b φ α β F
  | _,_,_,_,@Route.comp _ T _ _ _ _ _ r t,P,U,φ,α,γ,I =>
    ∃ (Q : LocRingSpC) (f : Q ⟶ P) (g : U ⟶ Q) (β : SheetPresentation n T Q),
      φ = g ≫ f ∧ SheetDescent r f α β I ∧ SheetDescent t g β γ (f.val.base ⁻¹' I)

namespace SheetDescent

theorem comp (v : SheetDescent r φ α α₁ I) (u : SheetDescent r₁ ξ α₁ α₂ (φ.val.base ⁻¹' I)) :
    SheetDescent (r.comp r₁) (ξ ≫ φ) α α₂ I := ⟨_,_,_,α₁,rfl,v,u⟩

theorem path (v : SheetDescent r φ α α₁ I) : ProperPath r α.ideal α₁.ideal := by
  induction r generalizing P U with
  | chart i => exact v.path
  | blow b =>
    obtain ⟨_,e⟩ := v
    exact e.path
  | comp r t ih it =>
    obtain ⟨_,_,_,_,_,u,w⟩ := v
    exact (ih u).comp (it w)

end SheetDescent

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
