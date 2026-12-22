module

public import ANNS.ChapterIII.SyncProjectSkip

/-! # ANNS III.2.71–72. Preserving all visible centers under passage to abstract spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
variable {u₀ : Sequence P U} {v₀ : Sequence Q V}
    {u₂ : Sequence U X} {v₂ : Sequence V Y}

theorem Together.projected (o : Together a r s)
    (p : Mutual a) (j : a.Keeps α.ideal β.ideal)
    (l : SheetLink a α.proj β.proj z)
    (v : Projected r u₀ α α₁ I) (u : Projected s v₀ β β₁ J₀)
    (f : z.FitsIn I J₀) : Stagewise z u₀.route v₀.route := by
  induction o generalizing P Q U V with
  | apart b c => exact projected_apart b c p j l v u f
  | @apartRev _ _ _ _ _ _ _ _ a _ _ c b =>
    exact (projected_apart (a := a.flip) c b p.flip (Pairs.Keeps.flip j) l.flip u v f.flip).flip
  | blow b c g =>
    obtain ⟨_,_,d,rfl,x⟩ := v
    obtain ⟨_,_,e,rfl,y⟩ := u
    exact Stagewise.blow d e (x.center.compare y.center l g)
  | comp b _ ih it =>
    obtain ⟨_,_,_,_,rfl,x,y⟩ := v
    obtain ⟨_,_,_,_,rfl,k,t⟩ := u
    obtain ⟨d,g⟩ := b.descend p j l x.forget k.forget f
    exact (ih p j l x k f).comp d (it (p.carry α.size.manifold β.size.manifold b)
      (b.proper p.forward α.size β.size j x.path k.path) g y t (d.fits f))
  | first b _ ih =>
    obtain ⟨_,_,_,_,rfl,x,y⟩ := v
    obtain ⟨d,g⟩ := b.descend p.forward j l x.forget f.1
    exact Stagewise.first (b.projected p.forward j l x f.1) d
      (ih (p.left b) (b.proper p.forward α.size β.size j x.path) g y u (f.left d))
  | second c _ ih =>
    obtain ⟨_,_,_,_,rfl,x,y⟩ := u
    obtain ⟨d,g⟩ := c.descend_right p.backward j l x.forget f.2
    exact Stagewise.second (c.projected p.backward (Pairs.Keeps.flip j) l.flip x f.2) d
      (ih (p.right c) (c.proper_right p.backward α.size β.size j x.path) g v y (f.right d))

theorem ProfileChain.projected {d₁ d₂ : ℕ}
    (x : ProfileChain (n+1) d₁ α.ideal r α₁.ideal)
    (y : ProfileChain (n+1) d₂ β.ideal s β₁.ideal)
    (v : Projected r u₀ α α₁ I) (u : Projected s v₀ β β₁ J₀)
    (f : z.FitsIn I J₀) : Stagewise z u₀.route v₀.route := by
  have h := sameIdeal.both α.ideal β.ideal
  have j : (sameIdeal α.ideal β.ideal).Keeps α.ideal β.ideal := sameIdeal.keeps _ _
  exact (x.compare y α.size β.size h j).projected h j (α.initial β z) v u f

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
