module

public import ANNS.ChapterIII.SyncDetachedDescent

/-! # ANNS III.2.71–72. Descent of compared histories on abstract singular spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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

theorem Together.descend (o : Together a r s)
    (p : Mutual a) (j : a.Keeps α.ideal β.ideal)
    (l : SheetLink a α.proj β.proj z)
    (v : SheetDescent r φ α α₁ I) (u : SheetDescent s ψ β β₁ J₀)
    (f : z.FitsIn I J₀) :
    ∃ d : z.Above φ ψ, SheetLink (a.carry π ρ) α₁.proj β₁.proj d.upper := by
  induction o generalizing P Q U V with
  | apart b c => exact apart_descent b c p j l v u f
  | @apartRev _ _ _ _ _ _ _ _ a _ _ c b =>
    obtain ⟨d,t⟩ := apart_descent (a := a.flip) c b p.flip (Pairs.Keeps.flip j) l.flip u v f.flip
    exact ⟨d.flip,t.flip⟩
  | blow b c g =>
    obtain ⟨_,x⟩ := v
    obtain ⟨_,y⟩ := u
    exact x.both y p.forward j l g
  | comp b _ ih it =>
    obtain ⟨_,_,_,_,rfl,v₀,v₁⟩ := v
    obtain ⟨_,_,_,_,rfl,u₀,u₁⟩ := u
    obtain ⟨d,g⟩ := ih p j l v₀ u₀ f
    obtain ⟨e,h⟩ := it (p.carry α.size.manifold β.size.manifold b)
      (b.proper p.forward α.size β.size j v₀.path u₀.path) g v₁ u₁ (d.fits f)
    rw [← Pairs.carry_comp]
    exact ⟨d.comp e,h⟩
  | first b _ ih =>
    obtain ⟨_,_,_,_,rfl,v₀,v₁⟩ := v
    obtain ⟨d,g⟩ := b.descend p.forward j l v₀ f.1
    obtain ⟨e,h⟩ := ih (p.left b)
      (b.proper p.forward α.size β.size j v₀.path) g v₁ u (f.left d)
    rw [Pairs.carry,← Pairs.left_comp]
    exact ⟨d.appendLeft e,h⟩
  | second c _ ih =>
    obtain ⟨_,_,_,_,rfl,u₀,u₁⟩ := u
    obtain ⟨d,g⟩ := c.descend_right p.backward j l u₀ f.2
    obtain ⟨e,h⟩ := ih (p.right c)
      (c.proper_right p.backward α.size β.size j u₀.path) g v u₁ (f.right d)
    rw [Pairs.carry,← Pairs.right_comp]
    exact ⟨d.appendRight e,h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
