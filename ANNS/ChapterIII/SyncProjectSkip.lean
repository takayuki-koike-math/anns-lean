module

public import ANNS.ChapterIII.SyncProjected

/-! # ANNS III.2.71–72. An omitted ambient history is invisible on the abstract overlap -/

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
variable {u₀ : Sequence P U} {v₀ : Sequence Q V}
    {u₂ : Sequence U X} {v₂ : Sequence V Y}

theorem Detached.projected (o : Detached a r)
    (p : a.Generated) (j : a.Keeps α.ideal β.ideal)
    (l : SheetLink a α.proj β.proj z) (v : Projected r u₀ α α₁ I)
    (f : range z.left.val.base ⊆ I) :
    Event.view z.left (events u₀.route) = [] := by
  induction r generalizing P U with
  | chart i =>
    obtain ⟨_,_,rfl,_⟩ := v
    rfl
  | blow b =>
    obtain ⟨_,_,c,rfl,h⟩ := v
    exact Event.empty_blow c (h.center.miss l o)
  | comp r s ih it =>
    obtain ⟨_,_,_,_,rfl,x,y⟩ := v
    obtain ⟨e,g⟩ := o.1.descend p j l x.forget f
    exact Event.empty_comp e (ih o.1 p j l x f)
      (it o.2 (o.1.left p) (o.1.proper p α.size β.size j x.path)
        g y (e.first.full.le.trans (preimage_mono f)))

theorem projected_apart (o : Detached a r) (q : Detached (a.left π).flip s)
    (p : Mutual a) (j : a.Keeps α.ideal β.ideal)
    (l : SheetLink a α.proj β.proj z)
    (v : Projected r u₀ α α₁ I) (u : Projected s v₀ β β₁ J₀)
    (f : z.FitsIn I J₀) : Stagewise z u₀.route v₀.route := by
  obtain ⟨d,h⟩ := o.descend p.forward j l v.forget f.1
  apply Stagewise.apart (o.projected p.forward j l v f.1)
  rw [← Event.view_unchanged d]
  exact q.projected (p.left o).backward (Pairs.Keeps.flip
    (o.proper p.forward α.size β.size j v.path)) h.flip u (f.left d).2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
